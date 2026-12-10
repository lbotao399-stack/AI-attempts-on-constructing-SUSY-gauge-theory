"""Exact finite algebra/source checks; test Gibbs ring is not the Wilson ensemble."""
from fractions import Fraction as F
from hashlib import sha1
from pathlib import Path
from functools import reduce
from operator import mul
from itertools import product
here=Path(__file__).resolve().parent
for folder,file,sha in [
 ('d06_r78','compressed_gibbs_heatbath.md','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
 ('r125_research','sector125.md','75126a179723d814f457bcee18e511b6274cae48'),
 ('r125_research','spectral_filter125.md','e802ee0039d2eef6e62c4b1daf56017bcc660d4c')]:
    p=here/file
    if not p.is_file():p=here.parent/folder/file
    raw=p.read_bytes(); assert sha1(('blob %d\0'%len(raw)).encode()+raw).hexdigest()==sha
# Entire noncommuting mass insertion with ties and the actual finite return.
checks=0
for b in range(1,7):
 for N in (12*b,12*b+1):
    lam=[F(1),F(7,8),F(7,8),F(2,3)]
    M=[[3,4,-1,2],[4,-2,7,1],[-1,7,5,-2],[2,1,-2,9]]
    Z=sum(l**N for l in lam)
    def corr(t):
        return sum(li**(N-t)*lj**t*M[i][j]**2 for i,li in enumerate(lam)
                   for j,lj in enumerate(lam))/Z
    a=[(b+k,1) for k in range(b)]+[(2*b+k,-1) for k in range(b)]
    direct=F(1,b)*sum(x*y*corr(i+j+1) for i,x in a for j,y in a)
    def H(z):return sum((z**j for j in range(b)),F(0))
    two=[]
    for i,x in enumerate(lam):
        for j,y in enumerate(lam):
            if x<=y:continue
            q=y/x; w=x**N*M[i][j]**2/Z/b
            f=w*q**(2*b+1)*H(q)**2*(1-q**b)**2
            r=w*q**(N-2*b-1)*H(1/q)**2*(1-q**(-b))**2
            assert r>0;two.append(f+r)
    assert direct==sum(two)>0
    checks+=1
# Alternating conditional update on an exact finite-range periodic Gibbs law.
n=8
states=list(product((-1,1),repeat=n))
w=[F(reduce(mul,[3 if s[i]==s[(i+1)%n] else 1 for i in range(n)],1)) for s in states]
E=[s[::2] for s in states]; O=[s[1::2] for s in states]
Z=sum(w)
def proj(f,labels):
    ws={}; rw={}
    for l,y,q in zip(labels,f,w):
        ws[l]=ws.get(l,0)+q
        rw[l]=rw.get(l,0)+q*y
    return [rw[l]/ws[l] for l in labels]
def ip(f,g):return sum(t*u*v for t,u,v in zip(w,f,g))/Z
def op(f,a,b,c):
    return [a*y+b*z+c*t for y,z,t in zip(f,proj(f,E),proj(f,O))]
def K(f):return op(f,0,F(1,2),F(1,2))
def B(f):return op(f,-1,1,1)
def A(f):return op(f,1,-F(1,2),-F(1,2))
z=0
for j in range(n):
    f=[s[j] for s in states]; pf=proj(f,E);qf=proj(f,O)
    for other,first in ((O,E),(E,O)):
        u=proj(f,first)
        rhs=proj(proj(u,other),first)
        assert rhs==B(B(u))==proj(B(B(f)),first)
        z+=1
    for shift in (3,4,5):
        g=[s[(j+shift)%n] for s in states]
        assert ip(f,A(g))==0
        assert ip(K(f),K(g))==ip(f,g)
        h=A(g)
        assert ip(f,A(h))==0
        z+=3
# Nontrivial centered canonical pair: signs under law (1+rho*x*y)/4.
for rho in (F(1,8),F(1,2),F(15,16),F(999,1000)):
    # unit Gram for h=(x+y)/sqrt(2+2rho); source projection prices for f=x.
    a=(1-rho)/2; Kkeep=1-a
    u2=(1+rho)/2
    bound=(1+rho**2)/(2*Kkeep)
    assert u2<=bound and rho**2==(1-2*a)**2 and a>0
# Real trigonometric Fejer bound via Chebyshev recurrence using exact cos(theta).
ng=0
for den in range(4,23):
 for k in range(den+1):
    x=F(k,den);y=1-2*x; T=[F(1),y]
    for l in range(2,24):T.append(2*y*T[-1]-T[-2])
    for m in range(1,23):
        g=(m+2*sum((m-j)*T[j] for j in range(1,m)))/m**2
        assert 0<=g<=1 and m*m*x*g<=1 and g<=2/(1+m*m*x)
        ng+=1
print(f"PASS: 3 Wilson source pins, {checks} exact noncommuting finite packet traces incl ties/returns, {z} conditional Gibbs projection/propagation equalities, 4 centered canonical pairs, {ng} Fejer bounds.")
