#!/usr/bin/env python3
"""Independent finite arithmetic/transport checks for R117 sandwich.
The ODE barrier, geometric path budget and operator estimates are analytical,
not certified by these finite checks.
"""
from fractions import Fraction as F
from math import factorial
from itertools import product
from random import Random
import sympy as S

# Exact interval Bessel-series ratio comparisons over independent n,beta grid.
# For positive series, a geometric bound on the next-term ratio encloses
# all omitted terms. Check the square-free polynomial defining the proposed
# lower ratio barrier, avoiding floating-point Bessel evaluations.
def bessel_bounds(n,x,M=100):
    t=(x/2)**n/F(factorial(n)); low=t
    for k in range(1,M+1):
        t*= (x*x/4)/F(k*(n+k))
        low+=t
    rho=(x*x/4)/F((M+1)*(n+M+1))
    assert rho<1
    return low,low+t*rho/(1-rho)
nbes=0
for n in list(range(1,18))+[20,30,50]:
    for x in [F(1,19),F(1,3),F(3,2),F(7),F(17),F(41),F(67)]:
        lo,_=bessel_bounds(n+1,x); _,hi=bessel_bounds(n,x)
        r=lo/hi
        assert r*r+2*(n+1)/x*r>1
        nbes+=1

# Exact spin shift summation and downward-subset accounting.
nshift=0
for j2 in range(30):
    for d in range(13):
        assert sum(range(j2+2,j2+2*d+2))==2*j2*d+2*d*d+3*d
        down=sum(range(max(0,j2-2*d)+2,j2+2))
        assert down<=2*j2*d+2*d*d+3*d
        nshift+=1

# Independent rational constant check. exp(12/5)>8 by finite positive
# Taylor partial sum; this is the needed large-y comparison in small visits.
assert sum(F(12,5)**k/F(factorial(k)) for k in range(9))>8
assert F(1,2)+F(3,5)**2/(24*(1-F(3,5)**2/30))<F(13,25)
assert 1+F(1,2)*F(13,25)*(F(2)/F(19,20))**2<F(11,5)
assert F(11,5)*F(11,10)<F(5,2)
# A rational upper bound on exp(2.5)<13 by finite Taylor + geometric tail.
def exp_bounds(x,M=20):
    terms=[x**k/F(factorial(k)) for k in range(M+1)]
    lo=sum(terms)
    rho=x/F(M+1)
    assert rho<1
    return lo,lo+terms[-1]*rho/(1-rho)
assert exp_bounds(F(5,2))[1]<13
s,q=F(7,50),F(18,125)
R=(5*q)**4/(25*(1-5*q))
assert 13*R<1 and s/(1+5*s*s)>F(1,8)
# Tail physical exponent: log(10/7)=2 atanh(3/17)>6/17.
assert 4*F(22,10)*F(6,17)>3

# Exact revisit count on wrapped even tori, independent combinatorial DP.
# At time 0 a specified positive edge has just been traversed. Exclude
# reuse until final counted crossing. Check all k<=10, all orientations,
# including lengths where the N=4 torus wraps. This does not prove the
# general return argument (proved by parity and unique neighbors).
def steps(x,N):
    for axis in range(3):
        for sign in (-1,1):
            y=list(x); y[axis]=(x[axis]+sign)%N
            yield tuple(y),(axis,sign)
def ekey(x,y):return tuple(sorted((x,y)))
nreturn=0
for N in [4,6,8]:
  for axis0 in range(3):
    for sg0 in [-1,1]:
      a=(0,0,0); b=list(a); b[axis0]=sg0%N; b=tuple(b)
      target=ekey(a,b)
      states={(b,(axis0,sg0)):1}
      for k in range(1,11):
        found=0; nxt={}
        for (x,last),ct in states.items():
          for y,l in steps(x,N):
            if l==(last[0],-last[1]):continue
            if ekey(x,y)==target:
                found+=ct
                continue
            nxt[(y,l)]=nxt.get((y,l),0)+ct
        if k<4:assert found==0
        else:assert found<=5**(k-2)
        states=nxt;nreturn+=1

# Exact signed seam and noncommuting vector transport: on a 4^3 lattice,
# choose noncommuting signed-permutation adjoint matrices as link rotations.
# NB dynamic propagation tracks last directed step; compare against the
# claimed operator recurrence on multiple integer initial vectors.
rng=Random(117931)
N=4; sites=list(product(range(N),repeat=3)); dirs=list(product(range(3),(-1,1)))
def target(x,d):
    i,sign=d;y=list(x);y[i]=(x[i]+sign)%N;return tuple(y)
def rev(d):return d[0],-d[1]
# Determinant +1 signed permutations (90-degree adjoint rotations);
# AP spatial seam multiplies by -1.
rots=[((0,1,2),(1,1,1)),((1,2,0),(1,1,1)),((0,2,1),(1,1,-1)),((2,1,0),(-1,1,1))]
links={(x,i):rng.choice(rots) for x in sites for i in range(3)}
def perm_apply(v,R,transpose=False):
    p,sg=R
    if not transpose:return tuple(sg[k]*v[p[k]] for k in range(3))
    ans=[0]*3
    for k in range(3):ans[p[k]]=sg[k]*v[k]
    return tuple(ans)
def apply_step(v,x,d):
    i,sign=d
    lo=x if sign==1 else target(x,d)
    out=perm_apply(v,links[(lo,i)],transpose=sign==-1)
    return tuple(-a for a in out) if lo[i]==N-1 else out
def add(v,w):return tuple(a+b for a,b in zip(v,w))
def mul(v,c):return tuple(c*a for a in v)
z=(0,0,0)
def adj(f):
    out={x:z for x in sites}
    for x in sites:
      for d in dirs:out[x]=add(out[x],apply_step(f[target(x,d)],x,d))
    return out
def sumf(a,b,w):return {x:add(a[x],mul(b[x],w)) for x in sites}
nnb=0
for trial in range(4):
    f={x:tuple(rng.randrange(-3,4) for _ in range(3)) for x in sites}
    # Last excluded direction from x; DP builds all actual NB prefixes.
    dp={(x,last):f[x] for x in sites for last in dirs}
    prev=f;prev2=None
    for ell in range(1,8):
      val={x:z for x in sites}
      new={}
      for x in sites:
        term={}
        for d in dirs:
            term[d]=apply_step(dp[(target(x,d),d)],x,d)
            val[x]=add(val[x],term[d])
        for last in dirs:new[(x,last)]=add(val[x],mul(term[rev(last)],-1))
      # For ell=1 the previous DP has no excluded path (zero length).
      expected=adj(prev)
      if ell>=2:expected=sumf(expected,prev2,-(6 if ell==2 else 5))
      assert val==expected
      prev2,prev=prev,val
      dp=new;nnb+=1

# Exact finite Gaussian derivative formula, including paired CAR and
# semidirect left logarithmic derivative. Independent coherent matrix build:
# q=2 modes, so only even pair C lowers/raises by 2 and det multiplier
# Gamma(M)=diag(1,M,...,det M). Verify D F F^-1 from direct polynomial.
r=S.Rational(1,4); eps=S.Matrix([[0,1],[-1,0]])
I=S.eye(4); zero=S.zeros(4); I2=S.eye(2)
# c_0,c_1 in exterior basis (vac, e0, e1, e0^e1).
c0=S.zeros(4);c1=S.zeros(4);c0[0,1]=1;c0[2,3]=1;c1[0,2]=1;c1[1,3]=-1
c=[c0,c1]; cd=[x.T for x in c]
z0,z1=S.symbols('z0 z1',real=True)
njet=0
for it in range(8):
    B=S.Matrix([[S.Rational(5+it,7),S.Rational(1,11)],[S.Rational(1,11),S.Rational(7+it,8)]])
    D=S.Matrix([[1,2],[2,-1]])/17; E=S.Matrix([[2,-1],[-1,3]])/19
    A=(S.Rational(it+1,13)+z0/7-z1/9)*eps
    Bz=B+z0*D+z1*E
    Mz=r*Bz.inv(); L=I-sum((c[i]*A[i,j]*c[j]/(2*r) for i in range(2) for j in range(2)),zero)
    Lstar=L.T
    G=S.diag(1,Mz,Mz.det())
    Fz=S.simplify(L*Bz.det()*G*Lstar)
    # Direct logarithmic derivatives and second Leibniz derivative equality.
    vals={z0:0,z1:0}; F0=Fz.subs(vals); invF=F0.inv()
    for zz in (z0,z1):
      # dΓ((DM)M^-1) on two modes is diag(0,H,tr H).
      M0=Mz.subs(vals);DM=Mz.diff(zz).subs(vals); H=DM*M0.inv()
      dG=S.diag(0,H,S.trace(H))
      L0=L.subs(vals);LS0=Lstar.subs(vals);G0=G.subs(vals)
      raw=(S.trace(B.inv()*Bz.diff(zz))*I+L.diff(zz).subs(vals)*L0.inv()
         +L0*dG*L0.inv()+L0*G0*Lstar.diff(zz).subs(vals)*LS0.inv()*G0.inv()*L0.inv())
      assert raw==Fz.diff(zz).subs(vals)*invF
      njet+=1
    V=Fz.diff(z1)*Fz.inv()
    assert V.diff(z0).subs(vals)+V.subs(vals)*Fz.diff(z0).subs(vals)*invF==Fz.diff(z0,z1).subs(vals)*invF
    njet+=1

print(f"PASS {nbes} exact interval Bessel lower-ratio tests; {nshift} spin-shift accounts; 8 rational budget inequalities; {nreturn} wrapped NB return counts; {nnb} actual signed noncommuting transport recurrence fields; {njet} finite Gaussian logarithmic/second-jet identities")
