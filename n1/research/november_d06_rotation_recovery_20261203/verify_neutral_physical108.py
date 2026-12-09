"""Exact rational controls of the Wilson strip geometry and class-kernel gap.
NOT full SU(2) probability, mass covariance, or a continuum proof."""
from fractions import Fraction as Q
from math import factorial
from random import Random
R = Random(108)
I = tuple(map(Q,(1,0,0,0)))
def mul(q,t):
    a,b,c,d=q; A,B,C,D=t
    return (a*A-b*B-c*C-d*D,a*B+b*A+c*D-d*C,a*C-b*D+c*A+d*B,a*D+b*C-c*B+d*A)
def inv(q):
    return (q[0],-q[1],-q[2],-q[3])
def prod(seq):
    out=I
    for u in seq: out=mul(out,u)
    return out
def unit():
    a,b,c=(Q(R.randrange(-4,5),3) for _ in range(3))
    d=1+a*a+b*b+c*c
    return ((2-d)/d,2*a/d,2*b/d,2*c/d)
def d2(q,t):
    return sum((x-y)**2 for x,y in zip(q,t))
npatch=0
for n in (3,4,8,12,16):
    for sample in range(35):
        A=[unit() for _ in range(n)]; B=[unit() for _ in range(n)]; g=[unit() for _ in range(n)]
        E=[prod((A[i],g[(i+1)%n],inv(B[i]),inv(g[i]))) for i in range(n)]
        Ab=prod(A); Bb=prod((g[0],prod(B),inv(g[0])))
        assert d2(Ab,Bb)<=n*sum(2*(1-e[0]) for e in E)
        assert prod([prod((g[i],B[i],inv(g[(i+1)%n]))) for i in range(n)])==Bb
        npatch+=1
npacks=nloops=0
for r in range(1,7):
    for N in range(2*r,5*r+2):
        t=[(min(x%(2*r),2*r-x%(2*r)) if x<(N//(2*r))*2*r else 0) for x in range(N)]
        grad=[t[(x+1)%N]-t[x] for x in range(N)]
        assert sum(grad)==0 and all(abs(u)<=1 for u in grad)
        used=set(); loops=0
        for x in range(0,(N//(2*r))*2*r,2*r):
            for y in range(0,(N//(2*r))*2*r,2*r):
                assert sum(grad[x:x+r])*r==r*r
                for z in range(N):
                    rim={(x+i,y,z,1) for i in range(r)}|{(x+i,y+r,z,1) for i in range(r)}
                    rim|={(x,y+i,z,2) for i in range(r)}|{(x+r,y+i,z,2) for i in range(r)}
                    assert len(rim)==4*r and not used.intersection(rim)
                    used.update(rim)
                    loops+=1
        assert loops==(N//(2*r))**2*N
        npacks+=1; nloops+=loops
# Positive-series features for S(xy/4). Cauchy-Binet lower wedge:
# feature 1=(x²/4)/sqrt(3!), so for x in [1/2,1], y in [2,5/2],
# determinant >= ((4−1)/4)^2 / 6 = 3/32. Product of the self norms
# S(x²/4)S(y²/4) <= [1−(1/4)^2/6]^-1 [1−(25/16)^2/6]^-1.
D=Q(3,32)
Ub=1/((1-Q(1,4)**2/6)*(1-Q(25,16)**2/6))
assert 1-D/Ub < Q(39,40)**2
for n in range(30):
    assert factorial(2*n+1)>=6**n
    assert (2*n+2)*(2*n+3)>=6
print(f'PASS: {npatch} noncommuting rational quaternion rims, {npacks} periodic zero-flux packings / {nloops} disjoint square cylinders, exact two-feature normalized Γ < 39/40 on specified windows.')
