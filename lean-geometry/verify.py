"""Recompile the local Lean sources and audit the named theorems."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait


def names(text):
    ns = []
    result = []
    for line in text.splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        elif line.startswith('end ') and ns and line.split()[1] == ns[-1]:
            ns.pop()
        m = re.match(r"^(?:@\[[^\]]+\]\s+)?(?:noncomputable )?(theorem|lemma|def|abbrev)\s+([^\s:(\[{]+)", line)
        if m:
            result.append((m[1], '.'.join([*ns, m[2]])))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--report", type=Path, default=Path("verification.txt"))
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    sources = {'.'.join(p.relative_to(root).with_suffix('').parts): p
               for p in sorted(root.glob("LiftProof/**/*.lean"))}
    sources['LiftProof'] = root / 'LiftProof.lean'
    if not sources:
        raise RuntimeError("No Lean sources found")
    counts = {"theorems": 0, "definitions": 0}
    queries = {}
    dependencies = {}
    captured = {p: p.read_bytes() for p in sources.values()}
    for name, path in sources.items():
        code = captured[path].decode("utf-8")
        if re.search(r"\b(sorry|admit|unsafe|axiom|sorryAx|native_decide)\b", code):
            raise ValueError(name)
        queries[name] = names(code)
        if name != 'LiftProof' and not queries[name]:
            raise ValueError(name + ": no audit queries")
        for kind, _ in queries[name]:
            counts["theorems" if kind in ("theorem", "lemma") else "definitions"] += 1
        imports = re.findall(r"^import\s+(\S+)", code, re.M)
        dependencies[name] = set(imports).intersection(sources)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.19.0," not in version:
        raise RuntimeError(version)
    search = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    external = [p for p in search if p != root and not p.is_relative_to(root / ".lake" / "build")
                and not any((p / (module.replace(".", "/") + ".olean")).exists() for module in sources)]
    if not any((p / "Mathlib").is_dir() for p in external):
        parser.error("Run with lake env, or put the pinned mathlib build on LEAN_PATH.")
    checked = {}
    with tempfile.TemporaryDirectory(prefix="lift-lean-") as tmp:
        src, obj = Path(tmp)/"src", Path(tmp)/"obj"
        (src/'LiftProof').mkdir(parents=True)
        (obj/'LiftProof').mkdir(parents=True)
        environment = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [obj, *external])))
        for path in sources.values():
            (src / path.relative_to(root)).write_bytes(captured[path])

        def compile_one(name):
            path = sources[name]
            rel = path.relative_to(root)
            cmd = [args.lean, "-j", "2", "-DwarningAsError=true", "-o", str(obj / rel.with_suffix(".olean")), str(rel)]
            proc = subprocess.run(cmd, cwd=src, env=environment, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            if proc.returncode:
                raise RuntimeError(name + "\n" + proc.stdout)
            digest = hashlib.sha256(captured[path]).hexdigest()
            header = rel.as_posix() + "  SHA-256 " + digest
            if name != 'LiftProof':
                return [header]
            expected = dict((q,k) for values in queries.values() for k,q in values)
            for required in ['Lift96.lift_iff', 'Lift96.block_count', 'Lift96.support_sdp', 'Lift96.roots_by_index', 'Lift96.exact_support', 'Lift96.body_chain', 'Unbiased.rank_one_step', 'Lift96.suppression', 'Lift96.coordinate_section', 'Lift96.section_nonempty', 'Lift96.winner_slope', 'Lift96.simple_single', 'Lift96.face_classification', 'Lift96.section_exposed', 'Lift96.section_dimension', 'Lift96.section_nontrivial', 'Lift96.nonexposed_iff', 'Lift96.nonexposed_card', 'Lift96.exists_nonexposed', 'Lift96.geometry', 'Lift96.body_ball', 'Lift96.direct_two', 'Lift96.direct_exposed', 'Lift96.direct_iff_two', 'Lift96.extreme_geometry', 'Lift96.positive_faces']:
                if expected.get(required) != "theorem":
                    raise ValueError("Required theorem missing: " + required)
            if len(expected) != sum(map(len, queries.values())):
                raise RuntimeError("Duplicate names in audit")
            audit = src/"CheckAxioms.lean"
            audit.write_text("import LiftProof\n" + "".join("#print axioms "+s+"\n" for s in sorted(expected)),
                             encoding="utf-8")
            proc = subprocess.run([args.lean, "-j", "2", "-DwarningAsError=true", audit.name],
                                  cwd=src, env=environment, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            if proc.returncode:
                raise RuntimeError(proc.stdout)
            audits = []
            for theorem, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", proc.stdout):
                used = {a.strip() for a in axioms.split(",") if a.strip()}
                if not used.issubset(allowed):
                    raise RuntimeError(theorem + " uses " + str(used - allowed))
                audits.append(theorem + " [" + ", ".join(sorted(used)) + "]")
            audits.extend(t + " []" for t in re.findall(r"'([^']+)' does not depend on any axioms", proc.stdout))
            if sorted(a.split()[0] for a in audits) != sorted(expected):
                raise RuntimeError("Missing or duplicate audit names\n" + proc.stdout)
            return [header, "", *(expected[a.split()[0]]+" "+a for a in sorted(audits))]

        pending = set(sources)
        running = {}
        with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
            while pending or running:
                for name in sorted(pending.copy()):
                    if dependencies[name] <= checked.keys():
                        running[pool.submit(compile_one, name)] = name
                        pending.remove(name)
                if not running:
                    raise RuntimeError("Cyclic local imports " + str(pending))
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in finished:
                    name = running.pop(future)
                    checked[name] = future.result()
                    print("Verified " + name, flush=True)

    report = [version, "All local modules rebuilt in an empty object directory.",
              "Dependency and toolchain pins are in lakefile.toml and lean-toolchain.",
              "Compiler option: -DwarningAsError=true", ""]
    for name in sorted(checked, key=lambda n: (n == 'LiftProof', n)):
        report.extend(checked[name])
    report.extend(["", f"{len(checked)-1} proof modules and one aggregate import passed.",
                   f"{counts['theorems']} theorems, {counts['definitions']} definitions and abbreviations.", "Exit status 0."])
    if any(p.read_bytes() != data for p, data in captured.items()) or set(
            root.glob("LiftProof/**/*.lean")) | {root/'LiftProof.lean'} != set(captured):
        raise RuntimeError("Lean sources were changed while compiling")
    args.report.write_text("\n".join(report) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
