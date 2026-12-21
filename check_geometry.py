"""Numerical checks for Sections 5 to 7, independent of the Lean development.
Run with Python 3.11 or later and NumPy. No internet or file inputs.
"""
from itertools import combinations
from math import comb, factorial, prod, sqrt
from fractions import Fraction as F
import numpy as np

rng = np.random.default_rng(960021)
tol = 2e-8


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=tol, atol=tol)


def eigen(a):
    t, V = np.linalg.eigh(a)
    return t[::-1].copy(), V[:, ::-1].copy()


def flat(n):
    return np.ones((n, n)) / n


def spectrum(n, w, b=None):
    t = np.zeros(n) if b is None else np.array(b, dtype=float)
    for s in w:
        t = np.linalg.eigvalsh(np.diag(t) + s * flat(n))[::-1]
    return t


def power_crosscheck(b, w, t):
    """Compare the product over roots with the differential recurrence."""
    n = len(b)
    coeffs = np.atleast_1d(np.poly(b))
    for x in w:
        coeffs -= x / n * np.r_[0., np.polyder(coeffs)]
    close(np.poly(t), coeffs)
    close(t.sum(), sum(w) + b.sum())
    close(np.var(t), np.var(b) + (n - 1) * np.dot(w, w) / n**2)


def fan_test(X, d):
    """Direct PSD witnesses for each partial sum, even at repeated roots."""
    n = len(X)
    e, V = eigen(X)
    close(e.sum(), 1.)
    close(d.sum(), 1.)
    assert min(e) >= -tol and max(np.diff(d), default=0) <= tol
    assert max(np.cumsum(e - d)) <= tol
    for j in range(1, n):
        s = e[j - 1]
        Z = (V * np.maximum(0, e - s)) @ V.T
        assert np.linalg.eigvalsh(Z)[0] >= -tol
        assert np.linalg.eigvalsh(Z + s * np.eye(n) - X)[0] >= -tol
        close(j * s + np.trace(Z), sum(e[:j]))
        assert j * s + np.trace(Z) <= sum(d[:j]) + tol


def reverse(n, w, B):
    """Construct an optimal chain from the last setting to the first."""
    b, V0 = eigen(B)
    E = flat(n)
    t = b
    records = []
    for s in w:
        t, V = eigen(np.diag(t) + s * E)
        records.append(V)
    power_crosscheck(b, w, t)
    d = np.eye(n)[0]
    out = []
    for V in reversed(records):
        X = (V * d) @ V.T
        order = np.argsort(X.diagonal())[::-1]
        X = X[np.ix_(order, order)]
        fan_test(X, d)
        d = X.diagonal()
        out.append(X.sum() / n)
    X0 = (V0 * d) @ V0.T
    fan_test(X0, d)
    u = np.array(out[::-1])
    close(np.trace(B @ X0) + w @ u, t[0])
    return u, t


def feasible(n, k):
    """Mix eigenvalues at every step, independent of the direction tested."""
    d = np.eye(n)[0]
    out = []
    for _ in range(k):
        Q = np.linalg.qr(rng.normal(size=(n, n)))[0]
        c = rng.random()
        spec = c * d + (1 - c) * rng.permutation(d)
        X = (Q * spec) @ Q.T
        order = np.argsort(X.diagonal())[::-1]
        X = X[np.ix_(order, order)]
        fan_test(X, d)
        d = X.diagonal()
        out.append(X.sum() / n)
    return np.array(out[::-1])


def project(n, w, i, t):
    """Pencil test in a plane, including negative scaling and both axes."""
    E = flat(n)
    shorter = np.delete(w, i)
    A = np.diag(spectrum(n, shorter)) + w[i] * E
    a, Z = eigen(A)
    close(a, t)
    for c, b in ((0, -1), (1, 0), (-1, 0), (-2, 3), (3, -2)):
        v = b * w
        v[i] += c
        close(np.linalg.eigvalsh(c * E + b * A)[-1], spectrum(n, v)[0])
    return (Z[:, 0].sum() ** 2) / n, E, A, Z[:, 0]


def loss(u, q):
    u, q = np.clip([u, q], 0., 1.)
    return (sqrt(q * (1 - u)) - sqrt((1 - q) * u)) ** 2


def geometry():
    trials = planes = tests = binary = 0
    for n in range(1, 9):
        for k in range(1, n + 4):
            e = np.eye(k)[0]
            signed = rng.integers(-4, 5, size=k).astype(float)
            R = rng.normal(size=(n, n))
            B = (R + R.T) / 2
            zero = np.zeros_like(B)
            v = feasible(n, k)
            for w in (e, -e, np.zeros(k), np.ones(k), -np.ones(k),
                      -np.arange(k, dtype=float), signed, rng.normal(size=k)):
                reverse(n, w, B)
                u, t = reverse(n, w, zero)
                trials += 2
                close(spectrum(n, w[::-1]), t)
                assert v @ w <= t[0] + tol
                if n == 1:
                    close(u, np.ones(k))
                    continue
                m = int(np.count_nonzero(w))
                assert (abs(t[0] - t[1]) < tol) == (m <= n - 2 and max(w) <= 0)
                other, _ = reverse(n, rng.normal(size=k), zero)
                trials += 1
                if n == 2:
                    close(t[0], (sum(w) + np.linalg.norm(w)) / 2)
                for i in range(k):
                    p, E, A, z = project(n, w, i, t)
                    planes += 1
                    gap = t[0] - t[1]
                    if gap < tol:
                        continue
                    close(p, u[i])
                    short_poly = np.poly(spectrum(n, np.delete(w, i)))
                    close(p, np.polyval(np.polyder(short_poly), t[0]) /
                          (n * np.prod(t[0] - t[1:])))
                    for y in (v, other, u):
                        h = loss(y[i], u[i])
                        assert (t[0] - w @ y) / gap + tol >= h
                        assert h + tol >= (u[i] - y[i]) ** 2
                        tests += 1
                    if n == 2:
                        W = np.array([[1., 1.], [1., -1.]]) / sqrt(2)
                        signs = np.where(W.T @ z >= 0, 1., -1.)
                        for y in (0., .13, .5, .8, 1.):
                            r = W @ (signs * np.sqrt([y, 1 - y]))
                            close(r @ E @ r, y)
                            close((t[0] - r @ A @ r) / gap, loss(y, p))
                            binary += 1
    print("Feasible backward chains and support optima:", trials)
    print("Planar projection tests in five directions:", planes)
    print("Coordinate loss comparisons:", tests)
    print("Binary equality cases:", binary)


def coeff(n, w):
    """Exact elementary symmetric expansion, descending coefficients."""
    return [F((-1)**j * comb(n, j) * factorial(j), n**j) *
            sum(prod(s) for s in combinations(w, j)) for j in range(n + 1)]


def faces():
    checks = 0
    for n in range(2, 9):
        for m in range(1, n):
            b = n - m
            for y in ([], [3, -5, 2], [-4, -1, 0], [1, 1, 1, 1]):
                # The coefficient of T^m is recovered by exact forward
                # differences in T, using independent subset expansions.
                polys = [coeff(n, [-T] * m + y) for T in range(m + 1)]
                leading = [sum((-1)**(m - T) * comb(m, T) * a
                               for T, a in enumerate(v)) / factorial(m)
                           for v in zip(*polys)]
                target = coeff(b, [F(b * x, n) for x in y])
                assert leading == [0] * m + [
                    F(factorial(n), factorial(b) * n**m) * s for s in target]
                limit = b / n * spectrum(b, y)[0]
                vals = [spectrum(n, [-T] * m + y)[0] for T in (1, 10, 1000, 1e5)]
                assert all(u + tol >= v for u, v in zip(vals, vals[1:] + [limit]))
                assert vals[-1] - limit < 0.001
                checks += 1
        assert spectrum(n, [-1.] * n)[0] < 0
    print("Exact leading penalty coefficients and monotone limits:", checks)


def examples():
    assert coeff(4, [2, 3, 5]) == [1, -10, F(93, 4), -F(45, 4), 0]
    q, t = reverse(4, np.array([2., 3., 5.]), np.zeros((4, 4)))
    l = t[0]
    close(q[0], (l**2 - 6 * l + 45/8) / (3 * l**2 - 20 * l + 93/4))
    close(spectrum(4, [1, 1, 1])[0], 1 + np.cos(np.pi/9))
    v, _ = reverse(3, np.array([1., 0.]), np.zeros((3, 3)))
    close(.75 * v, [.75, .25])
    print("Worked examples for n = 4 passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    geometry()
    faces()
    examples()
    print("All geometry checks passed.")
