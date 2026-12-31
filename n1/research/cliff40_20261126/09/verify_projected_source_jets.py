"""Finite exact checks of joint projection, moving jet, and dressing algebra.
This is not a proof of chart analytic estimates or of physical radius admission.
Two SO(3) sites, two spin slots (6 eta/site). The 24 signed permutations
have the exact local invariant projector for <=2 active vector factors.
"""
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import factorial, comb
from random import Random
import sympy as sp

def clean(a): return {m:F(c) for m,c in a.items() if c}
def add(*args):
    out={}
    for a in args:
        for m,c in a.items(): out[m]=out.get(m,F(0))+c
    return clean(out)
def scale(a,c): return clean({m:c*x for m,x in a.items()})
def wedge(a,b):
    out={}
    for (m,z),c in a.items():
        for (n,w),d in b.items():
            if m&n or z&w: continue
            inv=sum((n&((1<<i)-1)).bit_count() for i in range(m.bit_length()) if m>>i&1)
            key=(m|n,z|w)
            out[key]=out.get(key,F(0))+(-1)**inv*c*d
    return clean(out)
ONE={(0,0):F(1)}
def power(a,n):
    r=ONE
    for _ in range(n): r=wedge(r,a)
    return r
def exp(a,d=12): return add(*(scale(power(a,n),F(1,factorial(n))) for n in range(d+1)))
def inv(a,d=6):
    n=add(ONE,scale(a,-1));return add(*(power(n,k) for k in range(d+1)))
def log(a,d=12):
    n=add(a,scale(ONE,-1));return add(*(scale(power(n,k),F((-1)**(k+1),k)) for k in range(1,d+1)))
def mon(i,j,c=1,z=0):
    assert i!=j
    return {( (1<<i)|(1<<j),z):F(c if i<j else -c)}

def parity(p): return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
rot=[]
for p in permutations(range(3)):
    for s in product((-1,1),repeat=3):
        if parity(p)*s[0]*s[1]*s[2]==1: rot.append((p,s))
assert len(rot)==24

def act(a,site,p,s):
    out={}
    for (m,z),c in a.items():
        new=[]; sign=1
        for i in range(m.bit_length()):
            if not m>>i&1: continue
            if 6*site<=i<6*(site+1):
                spin,col=divmod(i-6*site,3)
                new.append(6*site+3*spin+p[col]);sign*=s[col]
            else:new.append(i)
        sign*=parity(new)
        key=(sum(1<<i for i in new),z)
        out[key]=out.get(key,F(0))+sign*c
    return clean(out)
def proj(a,site):return scale(add(*(act(a,site,p,s) for p,s in rot)),F(1,24))
def joint(a):return proj(proj(a,0),1)

# Fixed exact labelled references with charged one-site terms, intersite
# terms, and moving (squarefree jet) coefficients; retained generators >=12.
# Each source exponent is even and positive Grassmann degree.
rng=Random(208143)
for trial in range(12):
    c=[F(rng.randrange(1,5),5) for _ in range(7)]
    a0=add(mon(0,12,c[0]),mon(3,13,c[1]),mon(1,14,c[2],1))
    a1=add(mon(6,15,c[3]),mon(9,16,c[4]),mon(7,17,c[5],2))
    a0=add(a0,scale(proj(a0,0),-1));a1=add(a1,scale(proj(a1,1),-1))
    assert not proj(a0,0) and not proj(a1,1)
    b=add(mon(2,8,c[6]),mon(4,10,F(2,7),1))
    dev=add(mon(5,13,F(1,3),2),mon(11,17,F(1,7)))
    e0,e1=exp(a0,6),exp(a1,6)
    w0,w1=proj(e0,0),proj(e1,1)
    iw0,iw1=inv(w0),inv(w1)
    assert wedge(w0,iw0)==ONE and wedge(w1,iw1)==ONE
    def t0(f):return wedge(iw0,proj(wedge(e0,f),0))
    def t1(f):return wedge(iw1,proj(wedge(e1,f),1))
    assert t0(ONE)==ONE and t1(ONE)==ONE
    direct=joint(exp(add(a0,a1,b,dev),9))
    dressed=wedge(wedge(w0,w1),t1(t0(exp(add(b,dev),9))))
    assert direct==dressed
    refdirect=joint(exp(add(a0,a1,b),9))
    zd=t1(t0(exp(add(b,dev),9)));zr=t1(t0(exp(b,9)))
    assert add(log(direct),scale(log(refdirect),-1))==add(log(zd),scale(log(zr),-1))
    # independent H factorization on disjoint active sites
    f=add(mon(0,12),mon(3,13));g=add(mon(6,14),mon(9,15))
    assert t1(t0(wedge(f,g)))==wedge(t0(f),t1(g))

# Shared site neutral products survive although each separate charge vanishes.
f=mon(0,12);g=mon(3,13)
assert not proj(f,0) and not proj(g,0) and proj(wedge(f,g),0)

# Exact independent derivative/degree grade weights and positive slack.
for _ in range(256):
    j=rng.randrange(1,7);theta=F(rng.randrange(1,9),10)
    assert (1+theta)**j-1<=j*2**(j-1)*theta
    lam=F(rng.randrange(1,9),10);r1=F(rng.randrange(1,6));r2=F(rng.randrange(1,6))
    c={(d,p,q,k):F(rng.randrange(0,9),9) for d in range(2,7,2) for p in range(3) for q in range(2) for k in range(j+1)}
    budget=sum(a*lam**d*r1**p*r2**q*theta**k for (d,p,q,k),a in c.items())
    for (d,p,q,k),a in c.items(): assert a<=budget/(lam**d*r1**p*r2**q*theta**k)

# Positive polynomial marked decoration bound (different from physical D/dV).
x=sp.symbols('x');E=sum(x**k/sp.factorial(k) for k in range(13));V=E-1-x
H=sum(V**l for l in range(7));D=sp.Poly(E*H,x);K=sp.Poly(sum(V**l/l for l in range(1,7)),x)
for poly in (D,K):
    coeff=poly.as_dict();der=poly.diff()
    for a in (sp.Rational(0),sp.Rational(1,3),sp.Rational(3,2)):
        marked=sum(m[0]*c*a**(m[0]-1) for m,c in coeff.items() if m[0])
        assert der.eval(a)==marked
        assert all(c>=0 for c in coeff.values())

# Actual flat same-cell Schur block formula for odd direct L: root Wilson
# diagonal 4, raw Q entry L^-2, Q^T Q entry L^-4, gamma3 eigenvalues ±1.
# Arithmetic test of the local spin term not a full finite volume inverse.
I=sp.eye(4);gamma=sp.diag(1,1,-1,-1)
for L in (3,5,7,9,11,13):
    q=sp.Rational(1,L**4);root=(4+q)*I
    B=-(I-gamma)/2+q*I-q*I*root.inv()*q*I
    eig=list(B.eigenvals())
    assert len(eig)==2 and abs(eig[0]-eig[1])==1
    assert max(map(abs,eig))>=sp.Rational(1,2)
# Check commutator identity exactly for a general invertible nonnormal matrix.
for _ in range(32):
    S=sp.Matrix(3,3,lambda i,j: rng.randrange(-3,4)+(10 if i==j else 0));P=sp.diag(1,0,0)
    assert S*P-P*S==-S*(S.inv()*P-P*S.inv())*S
print('PASS: 12 moving dressed two-site projection/reference-relative identities; 256 independent jet/degree budgets; 6 polynomial decoration checks; 6 actual flat local Schur formulas; 32 commutator identities; shared-H negative control')
