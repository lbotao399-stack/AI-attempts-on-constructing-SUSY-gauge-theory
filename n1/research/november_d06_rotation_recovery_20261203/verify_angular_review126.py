"""Independent repricing of the actual R123 angular majorant (exact fractions only)."""
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
from hashlib import sha1
base=Path(__file__).resolve().parent.parent
def pin(rel,expected):
  b=(base/rel).read_bytes()
  assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==expected
# These mathematical inputs are re-inspected, not modified.
for name,h in [('r123_research/gate123.md','c53d66161dbd8bcf0feae3b930ba43552916b1ed'),
 ('r122_research/tilt122.md','2f05a81153729052f078636cbe3f24ff5922a8e5'),
 ('r122_research/polar122.md','0bd69f540d55eb608aeaf3bc8b4e3733a8fcb72a'),
 ('r122_research/jsharp122.md','962be0f7cb2ce90a5e599b1fa0300e14dcc9ffd0'),
 ('r121_research/uniform121.md','73493c63424eb2c05b8146061e1a181f1db03e35')]:
  pin(name,h)
def exp_upper(t):
  # Taylor product factor bound by last retained term times a geometric tail.
  N=16; partial=sum(t**j/factorial(j) for j in range(N))
  return partial+t**N/factorial(N)/(1-t/(N+1))
Y=F(3,25);g=(1+Y)*F(101,100)**2/2
alpha=F(995,1000)*F(99,100)
d=F(43,100)
marg=alpha-4*g*d
assert marg>F(1,500)
# Integrand comparison for the actual truncated resultant angular distribution.
tail=0
for k in range(1001):
 r=d*k/1000
 assert 4*g*r*r-alpha*r <= -r/500
 tail+=1
N=3
def wrap(X): return tuple(x%N for x in X)
sites=list(product(range(N),repeat=3))
def shift(X,j):
 X=list(X);X[j]+=1; return wrap(X)
faces=[((x,i),(shift(x,i),j),(shift(x,j),i),(x,j))
       for x in sites for i in range(3) for j in range(i+1,3)]
edges=list(product(sites,range(3)))
assert all(sum(e in face for face in faces)==4 for e in edges)
# Real four-overlap and complex squared budget on actual cubic incidence.
examples=0
for seed in range(31):
 vals={e:F(((e[1]+2)*sum((u+1)*k for u,k in enumerate(e[0]))+seed)**2%29,37) for e in edges}
 assert sum(sum(vals[e] for e in face)**2 for face in faces)<=16*sum(x*x for x in vals.values())
 marks={e:int((vals[e]*37)%7) for e in edges}
 assert sum(sum(marks[e] for e in f) for f in faces)==4*sum(marks.values())
 assert sum(any(marks[e] for e in f) for f in faces)<=4*sum(v>0 for v in marks.values())
 examples+=1
cost=(1+1/Y)*8*F(104,100)**2+64
rho=F(199,10)
q=2*F(301,100)*exp_upper(F(188,1000))*exp_upper(F(1))/rho
assert q<F(995,1000)
assert cost<145
assert F(7,10)*exp_upper(F(35,100))<1
S=145*rho**2;Q=8*rho
assert (S+Q)*F(605,100000000)<F(349,1000)
# Path-length o(1) correction using b=beta^(1/3); beta R^2 has cross and count terms.
n=0
for b,d1,d2 in product(range(8,41),range(1,10),range(0,7)):
 beta=b**3; a=d1; D=d1+d2; R=rho*a/F(beta)+F(1,b*b)
 lhs=145*beta*R**2+8*D*R
 rhs=(S*a*a+Q*a*D)/beta+(290*rho*a+8*D)/b**2+F(145,b)
 assert lhs==rhs; n+=1
print(f'PASS 5 source pins; {tail} near truncated-tail guards; {examples} actual cubic four-incidence rosters; {n} exact radius expansion identities; strict per-mark, Cauchy and length slack')
