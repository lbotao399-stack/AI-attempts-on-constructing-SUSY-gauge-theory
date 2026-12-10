"""Exact finite controls for distinct-link IBP and a physical free 3^4 all-AP Wilson fixture."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import sympy as s

x,y=s.symbols('x y')
def integral(expr):
    return sum(c/s.Rational(i+1)/s.Rational(j+1)
               for (i,j),c in s.Poly(s.cancel(expr),x,y).terms())

# w has zero boundary flux; genuine interacting log weight, nonconstant b's.
for c in (1,2):
    z=1+c*x*y; w=(x*(1-x)*y*(1-y))**2*z**4
    j=-4*c*y/z; l=-4*c*x/z
    mx=s.cancel(s.diff(j,y)); assert mx==s.cancel(s.diff(l,x))
    score=lambda j,v:s.cancel(s.diff(w*j,v)/w)
    u,v=score(j,x),score(l,y)
    assert integral(w*u)==integral(w*v)==0
    assert integral(w*u*v)==integral(w*(mx**2+j*l*mx))
    for b,h in [(1+x*y,y+x**2),(x**2-y,x*y+y**2)]:
        # Raw product suffices as the means of the two scores vanish.
        left=integral(w*(-2*b-u)*(-2*h-v))
        right=integral(w*(4*b*h-2*(j*s.diff(h,x)+l*s.diff(b,y))+mx**2+j*l*mx))
        assert left==right
print("2 interacting rational Gibbs weights; mixed symmetry, centering, two IBPs, and 4 full neutral cross cases PASS")

# Actual four-spin, three adjoint colors, all antiperiodic and negative mass;
# exact AP momentum cosines at N=3 (k = ±pi/3,pi). Paired sums factor by axis.
I=s.I; eye=s.eye(2)
pa=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
gam=[s.kronecker_product(pa[0],p) for p in pa]+[s.kronecker_product(pa[1],eye)]
assert all(gam[i]*gam[j]+gam[j]*gam[i]==(2 if i==j else 0)*s.eye(4)
           for i,j in product(range(4),repeat=2))
L=[]
for j in range(3):
    L.append(s.Matrix(3,3, lambda a,b:s.LeviCivita(a,j,b)))
assert sum((v*v for v in L),s.zeros(3))==-2*s.eye(3)
co=(Q(1),Q(1,2),Q(-1,2),Q(-1),Q(-1,2),Q(1,2))
def cosine(t,n): return co[n%6] if t==0 else (-1)**(n%2)
from math import prod
@lru_cache(None)
def gr(r):
    val=[Q(0)]*5
    for t in product(range(2),repeat=4):
        cos=[cosine(v,1) for v in t]; mass=Q(-1,3)+sum(1-u for u in cos)
        den=mass*mass+sum(1-u*u for u in cos)
        w=Q(2**t.count(0),81)/den
        c=[cosine(v,n) for v,n in zip(t,r)]
        val[0]+=w*mass*prod(c)
        for i in range(4):
            a=(cosine(t[i],r[i]-1)-cosine(t[i],r[i]+1))/Q(2)
            val[i+1]+=w*a*prod(c[l] for l in range(4) if l!=i)
    return val[0]*s.eye(4)+sum((val[i+1]*gam[i] for i in range(4)),s.zeros(4))
def sub(u,v): return tuple(i-j for i,j in zip(u,v))
def hops(x,mu):
    y=tuple(v+int(n==mu) for n,v in enumerate(x)); g=gam[mu]
    return ((x,y,(s.eye(4)-g)/2,1),(y,x,(s.eye(4)+g)/2,-1))
def paired(x,mu,y,nu):
    # Tr K_e G K_f G, color sign reversed for backward derivative.
    return sum(a*b*(X*gr(sub(q,r))*Y*gr(sub(v,p))).trace()
               for p,q,X,a in hops(x,mu) for r,v,Y,b in hops(y,nu))/2
def D_times_G(r):
    v=(4-Q(1,3))*gr(r)
    for j in range(4):
        plus=tuple(n+int(k==j) for k,n in enumerate(r))
        minus=tuple(n-int(k==j) for k,n in enumerate(r))
        v-=((s.eye(4)-gam[j])*gr(plus)+(s.eye(4)+gam[j])*gr(minus))/2
    return v
o=(0,)*4
for r in [o,(0,0,1,0),(1,1,0,0),(0,-1,0,1)]:
    assert D_times_G(r).applyfunc(s.expand)==(1 if r==o else 0)*s.eye(4)
nonzero=0; blocks=0
for y in [(0,1,1,0),(1,1,1,0),(1,1,1,1)]:
    for mu,nu in product(range(2),repeat=2):
        k=s.expand(paired(o,mu,y,nu)); l=s.expand(paired(y,nu,o,mu)); assert k==l
        if k: nonzero+=1
        vals=[k*(v*w).trace() for v in L for w in L]
        assert all(z.is_rational for z in vals) and sum(z*z for z in vals)==12*k*k
        blocks+=9
assert nonzero>0
print(f"3^4 AP full Wilson: 16 Clifford pairs, 4 exact Dirac inverse sites, {blocks} rational mixed-polarization entries, {nonzero} nonzero angular edge pairs PASS")
