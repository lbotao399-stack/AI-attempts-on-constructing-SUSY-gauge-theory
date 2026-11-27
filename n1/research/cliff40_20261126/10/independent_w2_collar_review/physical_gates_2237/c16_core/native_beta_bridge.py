"""Pinned-caller and exact native SU2 noise-response arithmetic; no physical X guessed."""
from fractions import Fraction as F
from math import comb,factorial
from hashlib import sha256
from pathlib import Path
import json
HERE=Path(__file__).parent
for n,h in {'Block.lean':'f6c75b9e072cf30c89a7a5974d62584d37e429cc575f0c2203dea0a6a7a3c341',
 'native_body_face.md':'d865ad79af2fd359d8fe4621b4fe99e89262aafb7c83153647bf13de27acc8f8',
 'joint_mass_coarse_domain.md':'61d0a24786da387642fb661a42cdf62ecb5a991eb44c5be9b5ba75f056da9359'}.items():
 assert sha256((HERE/n).read_bytes()).hexdigest()==h
def M(j):
 n=j//2
 return F(comb(2*n,n),(n+1)*4**n) if j%2==0 else F(0)
def tilted(k,j):
 k=F(k);assert 0<=k<=2
 z=sum(k**n*M(n+j)/factorial(n) for n in range(43))
 return z,z+k**43/factorial(43)/(1-k/44)
def div(a,b):
 x=[i/j for i in a for j in b];return min(x),max(x)
def square(a):
 return a[0]**2,a[1]**2
def table(k):
 z=tilted(k,0); a=div(tilted(k,1),z); w2=div(tilted(k,2),z)
 v=w2[0]-a[1]**2,w2[1]-a[0]**2
 return a,v,square(square(a))
def outer(a):
 z=10**14
 return [str(F((a[0]*z).__floor__(),z)),str(F((a[1]*z).__ceil__(),z))]
for n in (1,2):
 a,v,t=table(n)
 assert a[0]>0 and v[0]>0 and t[1]<1
a,v,at0=table(0);assert a==(0,0) and v==(F(1,4),)*2 and at0==(0,0)
assert table(1)[2][1]<table(2)[2][0]
print(json.dumps(dict(scope='actual native independent SU2 noise kernel; predicted full fine law expectation X not evaluated',
 noise_zero_push_Haar=True,typed_beta_arguments_independent=True,
 table={str(k):dict(a=outer(a),variance=outer(v),loop_attenuation=outer(t)) for k in (0,1,2) for a,v,t in [table(k)]},
 physical_C16_projection_equivalence=False,X_margin=None),indent=2))
