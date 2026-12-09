"""R99 native independent mathematical referee; exact deterministic fixtures, no PR mutation."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import math
import sympy as sp

# Based walks in Z^3: signed projected areas are computed directly by the edge sums
# int x_i dx_j. No assumed plaquette filling or random walks enter this fixture.
planes=((0,1),(1,2),(0,2))
dirs=[(i,s) for i in range(3) for s in [-1,1]]
def walk_areas(n):
    sums=sp.zeros(3); count=Counter()
    for w in product(dirs,repeat=n):
        x=[0]*3; a=[0]*3
        for j,s in w:
            for k,(u,v) in enumerate(planes):
                if j==v: a[k]+=s*x[u]
            x[j]+=s
        if x==[0]*3: count[tuple(a)]+=1
    for a,m in count.items():
        v=sp.Matrix(a); sums+=m*v*v.T
    return sum(count.values()), sums
for n,closed in [(2,6),(4,90),(6,1860)]:
    count,T=walk_areas(n); assert count==closed and T==sp.eye(3)*T[0,0]
    if n==4: assert T==8*sp.eye(3)
    print('walk length, count, per-plane squared area:',n,count,T[0,0])

# Actual adjoint transport fixture on period 2 (AP seams on all axes).
# Directed links carry noncommuting 90-degree SO(3) rotations (signed perm matrices).
# The symmetric one-body hop and independent path word traces agree at each order.
R=(sp.eye(3), sp.Matrix([[1,0,0],[0,0,-1],[0,1,0]]),
   sp.Matrix([[0,0,1],[0,1,0],[-1,0,0]]),sp.Matrix([[0,-1,0],[1,0,0],[0,0,1]]))
sites=list(product(range(2),repeat=3)); S=sp.zeros(24); edges={}
for x in sites:
    i=sites.index(x)
    for j in range(3):
        nb=list(x); nb[j]=1-nb[j]; y=tuple(nb); k=sites.index(y)
        A=(-1 if x[j] else 1)*R[(i+2*j)%4]
        S[3*i:3*i+3,3*k:3*k+3]+=A
        S[3*k:3*k+3,3*i:3*i+3]+=A.T
        edges[(x,j,1)]=y,A
        edges[(y,j,-1)]=x,A.T
assert S==S.T
def trace_words(n,edges):
    s=0; origin=(0,0,0)
    def visit(x,B,n):
        if n==0: return sp.trace(B) if x==origin else 0
        return sum(visit(y,B*A,n-1) for j,d in dirs for y,A in (edges[x,j,d],))
    return visit(origin,sp.eye(3),n)
for n in (0,1,2,3,4):
    tr=trace_words(n,edges)
    assert tr==sp.trace((S**n)[:3,:3])
    print('AP matrix-vs-path trace',n,tr)
# Spin multiplicity cancels the one-half in the normalized hole trace.
x=sp.Rational(7,8); B=(3+x)*sp.eye(24)-S/2
spin_inv=sp.diag(B,B).inv(); J=(0,1,2,24,25,26)
assert sum(spin_inv[j,j] for j in J)/2==sp.trace(B.inv()[:3,:3])
assert sp.trace(B.inv()[:3,:3])>0

# Temporal Fourier Green kernel fixture with 2 cosh E=5/2 so exp(-E)=1/2:
# all coefficient equations, particularly the unit drive at t=0.
r=F(1,2); g=lambda t:r**abs(t)/(1/r-r)
for t in range(-6,7): assert (1/r+r)*g(t)-g(t+1)-g(t-1)==(t==0)
# Complex, genuinely nonreal Gram matrices (replacing them by real Gram
# matrices would miss the required conjugation).
ii=sp.I; Hp=sp.Matrix([[1,2+ii,-ii],[ii,1-ii,2]]); Hq=sp.Matrix([[ii,1,2-ii],[-1+ii,ii,3]])
D=sp.diag(1,2,3); V= D*Hp.H*Hp*D; W=D*Hq.H*Hq*D; T=Hp*D**2*Hq.H
S=sp.expand(sp.trace(V*W)); assert S==sum(sp.expand(z*sp.conjugate(z)) for z in T)
assert S==sum(sp.expand(V[i,j]*sp.conjugate(W[i,j])) for i,j in product(range(3),repeat=2))
assert S>0; print('complex Gram density / 96',S)
# Spherical mean of angular rank-two projector by signed-coordinate orbits;
# action on 2-forms in three dimensions dualizes to I-n n^t.
P=sp.zeros(3)
for i in range(3):
    e=sp.eye(3)[:,i]; P+=(sp.eye(3)-e*e.T)/3
assert P==sp.Rational(2,3)*sp.eye(3)
rad=F(math.factorial(3)**2,math.factorial(8))
assert F(2*3*4**2,36)*rad==F(1,420)
# Forward/backward thermal pairing with a nontrivial tied block.
lam=(F(1),F(1,2),F(1,2),F(1,4)); N=10; z=sum(x**N for x in lam)
A=sp.Matrix([[0,2,-1,0],[2,0,3,-2],[-1,3,0,2],[0,-2,2,0]])
def moments(t):
    fw=bw=tie=0
    for i,j in product(range(4),repeat=2):
        w=lam[i]**(N-t)*lam[j]**t*int(A[i,j])**2/z
        if lam[i]>lam[j]: fw+=w
        elif lam[i]<lam[j]: bw+=w
        else: tie+=w
    return fw,bw,tie
mid=sum(moments(N//2))
assert moments(0)[2]>0
for t in range(N//2):
    f,b,d=moments(t)
    assert b+d<=mid<=f+b+d and f+b+d==sum(moments(N-t)) and f+b+d>=sum(moments(t+1))
print('angular, simplex, Green-at-zero, degeneracy and strict backward checks PASS')
