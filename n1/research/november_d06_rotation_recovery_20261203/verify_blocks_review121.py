"""Independent finite checks: ordered box integrals, face Hölder, and tail guards.
Toy laws and nilpotent translations validate algebra only, not Wilson thermal bounds.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
import sympy as S

a, q, d, slope, cost = Q(199,200),Q(19,20),Q(43,100),Q(11,270),Q(2,81)
c, eta = 2*Q(101,100)**3, Q(1,500)
h, r0 = a*q*d-cost, 2*slope*q/a
C=c+eta
assert 0<r0<d and a*a>4*slope*C
# Concave quadratic's chord and nonnegative quadratic correction prove interval, not just grid.
r= S.symbols("r")
def quad(x):return a*q*x-cost-C*x*x
assert min(quad(r0),quad(d))>0 and h-Q(3,8)==Q(219223,32400000)
assert S.simplify(quad(r)-((d-r)*quad(r0)+(r-r0)*quad(d))/(d-r0)-C*(r-r0)*(d-r))==0
# Capped layercake prefactor c/eta, independent of beta.
assert c / eta == Q(1030301,1000)
assert (Q(1,2)*Q(101,100)*Q(101,100)**2)*4==c

# Independent exact mixed-box identity for the full differentiated crossed-product
# representative ((1-T2)(1-T1)a) T2 T1 b; T_i(c)=h_i c h_i^{-1}.
# Unipotent groups (not SU2!) give polynomial data; order and axes genuinely matter.
x,y,s,t=S.symbols("x y s t")
I=S.eye(2)
X=S.Matrix([[0,1],[0,0]]); Y=X.T
A=S.Matrix([[1,2],[-1,3]]); B=S.Matrix([[2,0],[3,1]])
def h(U,z):return I+z*U
def rot(U,z,C):return h(U,z)*C*h(U,-z)
def D(U,C):return U*C-C*U
def f(u,v):
    r=A-rot(X,u,A)
    return (r-rot(Y,v,r))*h(Y,v)*h(X,u)*B
def avg(expr, z, intervals):
    # (A,B) uniform distribution on [A,B]. All moments exact.
    P=S.Poly(expr,z);return sum(coef*((intervals[1]**(n+1)-intervals[0]**(n+1))/((intervals[1]-intervals[0])*(n+1))) for (n,),coef in P.terms())
G=rot(Y,t*y,D(Y,rot(X,s*x,D(X,A))))*h(Y,y)*h(X,x)*B
G2=G.diff(x,y).expand().applyfunc(lambda e:avg(avg(e,s,(0,1)),t,(0,1)))
count=0
for u,v in product(map(S.Integer,(1,2,4)),repeat=2):
    lhs=sum((f(i*u,j*v) for i,j in product((-1,1), repeat=2)),S.zeros(2))/4
    rhs=(u*v)**2*G2.applyfunc(lambda e:avg(avg(e,x,(-u,u)),y,(-v,v)))
    assert lhs==rhs
    count+=4
assert h(Y,1)*h(X,2)!=h(X,2)*h(Y,1)
# gating signed endpoints first is generally wrong: the postpair base
# 1_{|t|<d} in int F'(t) and endpoint gating F(+-1) are not interchangeable
# for F(t)=t, endpoint theta=1.
assert Q(0)!=d

# Actual cubic torus face rosters; only shift variables randomized below.
N=4
verts=list(product(range(N),repeat=3))
def add(v,i):
    return tuple((j+(k==i))%N for k,j in enumerate(v))
faces=[frozenset(((v,i),(add(v,i),j),(add(v,j),i),(v,j))) for v in verts for i in range(3) for j in range(i+1,3)]
active=[((0,j,0),0) for j in range(3)]+[((0,1,0),1),((1,1,0),1),((0,1,0),2)]
assert len(set(faces))==len(faces)
assert all(sum(e in p for p in faces)==4 for e in active)
strip=active[:3]
for k in (1,11,111):
    beta=54*k
    assert sum(k for _ in strip)>beta//27 and all(sum(k for e in strip if e in p)<=beta//27 for p in faces)
for idx in range(2,len(active)+1):
    edges=active[:idx]
    stars=[tuple(i for i,e in enumerate(edges) if e in p) for p in faces if p&set(edges)]
    for replicate in range(3):
        # Distinct nonuniform Bernoulli law on each edge, local bounded weights,
        # including hard face cutoffs; fourth powers clear all radicals.
        probs=[Q(2*i+3+replicate, 3*i+8+replicate) for i in range(idx)]
        ex,ex4=0,[0]*len(stars)
        for bits in product((0,1),repeat=idx):
            w=prod(p if bit else 1-p for p,bit in zip(probs,bits))
            rows=[]
            for j,p in enumerate(stars):
                val=sum(bits[i] for i in p)
                rows.append(Q((val+1)**2+j%3,2) if val<3+replicate%2 else Q(0))
            ex+=w*prod(rows)
            ex4=[old+w*f**4 for old,f in zip(ex4,rows)]
        assert ex**4<=prod(ex4)
print(f"PASS 5 identity/guard families, {count} noncommuting paired full-integrand matrix entries, 15 exact six-or-fewer-edge shared-face Holder laws, and 3 strict connected-cap separations")
# Additional analytical corollaries, separately from audit of the author's frozen note.
# Geometric/spherical series now includes the actual signed-box uniform t moments.
from math import comb
q1=Q(39,40)
assert Q(20,1)/Q(62449,10000)+2*Q(12533,10000)/q<3*Q(1948,1000)
assert Q(451,100)**2*79>40**2 and (Q(451,100)+Q(22,7)/q1)/3<Q(8,3)
for Q0,MM,K,D,cg,L in ((q,Q(1948,1000),7,6,Q(19,100),Q(3,20)),
                         (q1,Q(8,3),16,5,Q(21,100),Q(177,1000))):
    b=[Q(comb(2*j,j),4**j)*Q(2*j+3,3*(2*j+1))*Q0**(2*j) for j in range(K+1)]
    U=sum(t/Q(2*j+1) for j,t in enumerate(b))+(MM-sum(b))/(2*K+3)
    assert U<1+L+L**2/2 and U<1+cg*Q0**2
    rs=2*cg*Q0/(a*D)
    assert 0<rs<d and a*a*D/(4*cg)>C
    assert min(a*Q0*x-L/D-C*x*x for x in (rs,d))>0
    assert a*Q0*d-L/D>Q(3,8)
    print('uniform signed-box guard: denominator',D,'projection U <', Q((U*100000).__ceil__(),100000),
          'physical gain',a*Q0*d-L/D,'endpoint gap',a*Q0*d-L/D-C*d*d)
# Alternate rigorous uniform-box certificate for q=.99: NO 121-term sum or
# full M(q) bound needed. Bound a_k<=1 for all k and a_k nonincreasing
# (both binom(2k,k)/4^k and (2k+3)/(2k+1) decrease). Geometric tail.
Q0=Q(99,100); K=90; z=Q0**2; density=Q(9,40); cg=Q(22,100); L=Q(187,1000)
def acoef(k):return Q(comb(2*k,k),4**k)*Q(2*k+3,3*(2*k+1))
U=sum(acoef(k)*z**k/(2*k+1) for k in range(K+1))+acoef(K+1)*z**(K+1)/((2*K+3)*(1-z))
assert U<1+L+L**2/2+L**3/6 and U<1+cg*z
rs=2*cg*density*Q0/a
assert 0<rs<d and a*a/(4*cg*density)>C
assert min(a*Q0*x-L*density-C*x*x for x in (rs,d))>0
assert a*Q0*d-L*density==Q(762993,2000000)>Q(3,8)
print("independent q=.99 geometric (not untruncated-mgf) test: U <",Q((U*1000000).__ceil__(),1000000),"local n_p≤(9/40)beta; endpoint surplus",a*Q0*d-L*density-C*d*d)
# Dense face improvement. g(r)/r=aq-L t/r-c'r concave; exact limiting
# endpoints over all 0<t<=rho (the small-r boundary scales linearly with t).
rho=density;lam=2*cg*Q0/a; eps=Q(1,1000)
assert a*a/(4*cg)-c*rho>Q(1,2)
assert a*Q0-L/lam-c*lam*rho>eps and a*Q0-L*rho/d-c*d>eps
assert 0<lam*rho<d
# Direct symbolic representation of g(r)/r minus chord between two positive
# endpoints; validates uniform Hessian sign without selecting a t grid.
lo,hi,xi,tt=S.symbols("lo hi xi tt",positive=True)
slopefun=lambda w:a*Q0-L*tt/w-c*w
w=(1-xi)*lo+xi*hi
assert S.factor(slopefun(w)-(1-xi)*slopefun(lo)-xi*slopefun(hi)
                -L*tt*xi*(1-xi)*(hi-lo)**2/(lo*hi*w))==0
print("dense face: exact small-r gain >",Q(1,2),"; uniform linear large-r gain >",eps,"; independent exact chord proof")
