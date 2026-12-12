"""Exact rational/symbolic finite R182 checks, no simulation of Wilson law."""
from fractions import Fraction as Q
from math import comb, factorial
import sympy as sp

def diff(xs, j):
    for _ in range(j):
        xs = [b-a for a,b in zip(xs, xs[1:])]
    return xs

def circ_diff(xs, j):
    for _ in range(j):
        xs = [xs[(i+1)%len(xs)]-v for i,v in enumerate(xs)]
    return xs

def g(q, n):
    pw = [q**t for t in range(n+1)]
    return [(pw[t]+pw[n-t])/(1+pw[n]) for t in range(n)]

def geometric(j, n, q):
    return (1-q)**j * sum(comb(t+j-1,j-1)*q**t for t in range(n))

endpoints = 0
for q in map(Q, ["0","1/11","1/5","1/2","7/8","101/103","199/200","1"]):
    for j in range(1,9):
        for L in (32,51,70):
            R=2*j+5
            r=R//2
            limit=Q((2+j)**(j-1)*factorial(j-1))
            if R>L-R-j:
                continue
            for reversed_ in (False,True):
                xs=[q**(L-a if reversed_ else a) for a in range(L+1)]
                dx=diff(xs,j)
                total=Q(0)
                for a in range(R,L-R-j+1):
                    n=L-r-a-j if reversed_ else a-r
                    D=1+min(a,L-a)
                    z=(q**r)*(1-q)**j*q**n
                    assert dx[a] == (z if reversed_ else (-1)**j*z)
                    assert D**(j-1) <= limit*comb(n+j-1,j-1)
                    total += D**(j-1)*abs(dx[a])
                    endpoints += 3
                assert total <= limit*q**r
                if j==1:
                    assert sum(abs(v) for v in dx[R:L-R]) == abs(xs[L-R]-xs[R])
                assert geometric(j,L,q) <= 1
# Exact complex Fourier summation identity, using the unit-circle condition z^-1.
q,z=sp.symbols("q z", nonzero=True)
assert sp.factor(1/(1-q*z)+q/(z-q)-(1-q*q)/((1-q*z)*(1-q/z))) == 0
phi = sp.Poly(z**4+1,z)
def reduce(expr):
    return sp.rem(sp.Poly(sp.expand(expr),z,domain=sp.QQ),phi).as_expr()
# Primitive eighth root, arithmetic in Q[z]/(z^4+1).
fourier = 0
for N in (16,24,32,64):
    for r in (Q(1,2),Q(7,8),Q(31,32),Q(0)):
        xs=g(r,N)
        f=reduce(sum(xs[t]*z**(t%8) for t in range(N)))
        assert reduce(f*(1-r*z)*(1-r*z**7)-(1-r**N)*(1-r*r)/(1+r**N)) == 0
        assert reduce(sum(z**(t%8) for t in range(N))) == 0
        fourier+=2
# Mixture of traces with genuine positive reflected squares and exact mean zero.
mixed=0
for N in (8,12,16,24,32,48):
    r,s=1-Q(1,N),1-Q(1,N*N)
    u,v=g(r,N),g(s,N)
    c=sum(u)/sum(v)
    h=[a-c*b for a,b in zip(u,v)]
    assert sum(h)==0
    assert h[0]>Q(1,20) and h[N//2]<-Q(1,40)
    assert sum(map(abs,h))/N>Q(1,40)
    for j in range(1,5):
        Dh=circ_diff(h,j)
        vv=[1+min(t,N-t) for t in range(N)]
        assert max(w**j*abs(x) for w,x in zip(vv,Dh)) < (2*j+3)**j * 2**(j+1)
        assert sum(w**(j-1)*abs(x) for w,x in zip(vv,Dh)) < (2*j+3)**j * 2**(j+1)
        mixed+=2
print(f"PASS: {endpoints} exact endpoint/kernel assertions; {fourier} exact cyclotomic Fourier and zero-mean assertions; {mixed} mixed variation assertions for six exact zero-sum profiles.")
