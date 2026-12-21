"""Exact tests for selected sums. Python 3.10+, standard library only.
Matrices act on H^4. Integers are unbounded. real trace = complex trace / 2.
An outcome matrix in this file is FOUR TIMES the projector.
"""
from itertools import combinations, permutations, product
from math import factorial, comb, prod
from fractions import Fraction as F

z=(0,0,0,0)
e,i,j,k=[tuple(int(a==b) for b in range(4)) for a in range(4)]
D=range(4)
def mul(q,r):
    a,b,c,d=q
    w,x,y,t=r
    return a*w-b*x-c*y-d*t,a*x+b*w+c*t-d*y,a*y-b*t+c*w+d*x,a*t+b*y-c*x+d*w
def conj(q):
    a,b,c,d=q
    return a,-b,-c,-d
def sm(seq):
    return tuple(map(sum,zip(*seq)))
def times(n,G):
    return tuple(tuple(n*v for v in q) for q in G)
def dot(G,L):
    return tuple(sm(mul(G[4*a+c],L[4*c+b]) for c in D) for a in D for b in D)
def add(*L):
    return tuple(map(sm,zip(*L)))
def tr(G):
    return sum(G[5*a][0] for a in D)
def mat(r):
    return tuple(mul(r[a],conj(r[b])) for a in D for b in D)
I=tuple(e if a==b else z for a in D for b in D)
Z=times(0,I)
def basis(phase):
    return [mat([tuple((-1 if (a&b).bit_count()%2 else 1)*x for x in phase[a]) for a in D]) for b in D]
P=[times(4,mat([e if a==b else z for a in D])) for b in D]
Q=basis([e]*4)
R=basis([e,i,j,k])
T=basis([e,j,k,i])
def moments(w,p):
    # Newton sums of the polynomial of the four scaled roots
    c=[1]+[(-1)**l*prod(range(5-l,5))*sum(prod(u) for u in combinations(w,l)) for l in range(1,5)]
    a=[4]
    for l in range(1,p+1):
        a.append(-sum(c[u]*a[l-u] for u in range(1,min(l,5)))-(l*c[l] if l<=4 else 0))
    return a,c
def cycle(A):
    X,*B=A
    def term(h):
        Y=X
        for V in h:
            Y=dot(Y,V)
        return dot(Y,X)
    return add(*(term(h) for h in permutations(B)),times(-4*factorial(len(B)),X))
def test(B,w):
    # Characteristic data and the conditional averages of every power to degree 8
    a,c=moments(w,8)
    cond=[[[Z]*9 for _ in D] for _ in B]
    for ix in product(D,repeat=len(B)):
        S=add(*(times(t,L[h]) for t,L,h in zip(w,B,ix)))
        Y=I
        char=I
        for t in range(9):
            assert tr(Y)==a[t]
            if 0<t<=4:
                char=add(dot(char,S),times(c[t],I))
            for u,h in enumerate(ix):
                cond[u][h][t]=add(cond[u][h][t],Y)
            Y=dot(S,Y)
        assert char==Z
    for u,L in enumerate(B):
        for h,X in enumerate(L):
            for t,Y in enumerate(cond[u][h]):
                # 4*q = tr(X*Y), where q is its compression to ran X/4
                q4=tr(dot(X,Y))
                assert tr(Y)==4**(len(B)-1)*a[t]
                assert times(12*4,Y)==add(times(3*q4,X),times(4*tr(Y)-q4,add(times(4,I),times(-1,X))))
    print("Weighted spectra and conditional powers",w,"OK")
def gap(B):
    m=len(B)
    total=[0]*(2*m+1)
    sq=0
    for A in product(*B):
        S=add(*A)
        Y=I
        for t in range(2*m+1):
            total[t]+=tr(Y)
            Y=dot(S,Y)
        v=cycle(A)
        sq+=tr(dot(v,v))
    a,_=moments([1]*m,2*m)
    errors=[F(F(x,4**m)-y,4**t) for t,(x,y) in enumerate(zip(total,a))]
    # The full compression residual carries the scale factor 4**(m+1).
    assert not any(errors[:-1])
    assert errors[-1]==F(m*sq,4**(3*m+2))
    print("First possible gap",2*m,errors[-1])
    return errors[-1]
def main():
    for L in [P,Q,R,T]:
        assert add(*L)==times(4,I)
        for a,b in product(D,repeat=2):
            assert dot(L[a],L[b])==(times(4,L[a]) if a==b else Z)
    for triple in combinations([P,Q,R,T],3):
        for A in product(*triple):
            for u in range(3):
                assert cycle(A[u:]+A[:u])==Z
        test(triple,[2,3,5])
    for w in ([0,3,1], [-2,0,0], [-2,1,-5], [-5,-1,-3], [0,0,0]):
        test([P,Q,R],w)
    assert gap([P,P])>0
    assert gap([P,Q,R])==0
    from collections import Counter
    counts=Counter()
    for a,b,c,d in product(P,Q,R,T):
        v=cycle([d,a,b,c])
        counts[tr(dot(v,v))]+=1
    assert counts=={1024:192,9216:64}
    print('Fourth compression counts',sorted(counts.items()))
    assert gap([P,Q,R,T])==F(3,256)
    print("All exact checks passed.")
if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    main()
