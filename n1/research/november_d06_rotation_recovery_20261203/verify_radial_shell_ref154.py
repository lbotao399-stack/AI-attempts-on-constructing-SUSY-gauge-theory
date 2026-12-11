"""R154 independent finite diagnostics for two-layout conditioning, Gauss sums, radial shells."""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from pathlib import Path
from math import gcd
import sys

D=Path(sys.argv[1])
pins={'pressure_moment_dictionary151.md':'a67f28be5e27527231a960e25045ab0da32dbaed',
      'single_shear152.md':'660d61a5ebbb486f89918d2a2c01637cad5f91cf',
      'actual_variance_endpoint.md':'fe2de8ad9142b770af4af3c92f6054351554e8e0',
      'angular_band153.md':'34f10ebeb6d1f4913c6a9076b62a0f976b66a844'}
for f,h in pins.items():
    b=(D/f).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h

# Full finite Markov law, NOT a Wilson surrogate: test separate-layout vs
# diagonal-layout projections, exact denominator and nonlinear marginal reader.
N=12
def w(s):
    ans=1
    for i in range(N):
        ans*=((3+(i%2)) if s[i]==s[(i+1)%N] else 1)*(2+s[i])
    return ans
T=list(product((-1,1),repeat=N)); weights=[w(s) for s in T]; Z=sum(weights)
def E(f):return sum(Q(v)*f(i,s) for i,(s,v) in enumerate(zip(T,weights)))/Z
def read(s,x):return s[x]+Q(1,3)*s[x-1]*s[x]
def layout(x,l,r):
    free={(i%N) for i in range(x-l,x+r+1)}; held=sorted(set(range(N))-free)
    ends=[(x-l-1)%N,(x+r+1)%N]; tables=[]
    for coordinates in [held,ends]:
        A={}
        for s,v in zip(T,weights):
            k=tuple(s[i] for i in coordinates)
            a,b=A.get(k,(Q(0),0))
            A[k]=(a+v*read(s,x),b+v)
        tables.append([A[tuple(s[i] for i in coordinates)][0]/A[tuple(s[i] for i in coordinates)][1] for s in T])
    assert tables[0]==tables[1]  # exact cancellation to annulus, not just same E.
    return tables[0]
X=[layout(0,1,1),layout(0,2,1)]; Y=[layout(6,1,1),layout(6,1,2)]
assert X[0]!=X[1] and Y[0]!=Y[1]
true=E(lambda i,s:read(s,0)*read(s,6))
for x,y in product(X,Y): assert E(lambda i,s:x[i]*y[i])==true
assert E(lambda i,s:(X[0][i]+X[1][i])*(Y[0][i]+Y[1][i])/4)==true
assert E(lambda i,s:((X[0][i]+X[1][i])/2)**2)<E(lambda i,s:read(s,0)**2)
# Complete Gauss absolute-square evaluation using actual primitive roots in
# finite fields; check all h in the difference variable (including even q).
p=1009 # q must divide p-1; another prime covers coprime-to-1008 denominators.
primes=[1009,2017,2521,4621]
def primitive(q,p):
    return next(x for x in range(1,p) if pow(x,q,p)==1 and all(pow(x,j,p)!=1 for j in range(1,q)))
gauss=even=0
for q in range(1,32):
    pp=next((p for p in primes if (p-1)%q==0),None)
    if pp is None: continue
    om=primitive(q,pp); e=[pow(om,i,pp) for i in range(q)]
    for A in range(q):
        if gcd(A,q)!=1: continue
        for m in range(q):
            gp=sum(e[(A*x*x+m*x)%q] for x in range(q))%pp
            gm=sum(e[(-A*x*x-m*x)%q] for x in range(q))%pp
            hh=[h for h in range(q) if 2*A*h%q==0]
            assert len(hh)==gcd(2,q)
            rhs=q*sum(e[(A*h*h+m*h)%q] for h in hh)
            assert (gp*gm-rhs)%pp==0
            gauss+=1;even+=q%2==0
# Exact integer H4 and shell Fourier Parseval, no float/quadrature.
R=12; H=[0]*(R*R+1); count=[0]*len(H)
for k in product(range(-R,R+1),repeat=4):
    n=sum(t*t for t in k)
    if n>R*R:continue
    count[n]+=1
    H[n]+=2*sum(t**4 for t in k)-n*n
assert all(H[n]==0 for n in range(0,len(H),2))
assert H[1]!=0 and any(H[n]<0 for n in range(1,len(H),2))
p=65537; L=256; om=pow(3,65536//L,p); assert pow(om,L//2,p)==p-1
ph=[pow(om,i,p) for i in range(L)]
theta=[sum(v*ph[n*x%L] for n,v in enumerate(H))%p for x in range(L)]
assert (sum(theta[x]*theta[-x] for x in range(L))-L*sum(v*v for v in H))%p==0
assert sum(abs(v) for v in H)**2<=len(H)*sum(v*v for v in H)
print(f'PASS {len(pins)} input pins; 4 independent-layout Markov projections and one deterministic average on {len(T)} exact configs; {gauss} modular complete Gauss-square fixtures ({even} even); {sum(count)} integer vectors / {len(H)} shell indices; even-shell zeros and {L}-frequency modular Parseval. No analytic or Wilson continuum formalization.')
