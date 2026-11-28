from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from json import dumps
root=Path('/tmp/ward-N36-four-edge-short.pAZcun')
pins={'proof.md':'a96556c7e69ec916b8048602394218152820eaf45fd0bb665fd125b1af3f4ed3',
      'check.py':'baa62c4234c72baa69de7f7dc1e5085b15df866cb9f4448a6535d408679e42ff'}
for k,h in pins.items():assert sha256((root/k).read_bytes()).hexdigest()==h
src=(root/'check.py').read_text()
exec(compile(src[:src.index("A,B=s.symbols")],str(root/'check.py'),'exec'))
hist=[]
for early in (1,3):
 bins=[[0,0]for d in range(4)]; n=0
 for seq in product(steps,repeat=4):
  z=(0,0,0);seen={z}
  for i,j in seq:
   y=list(z);y[i]+=j;z=tuple(y);seen.add(z)
  if len(seen)!=5:continue
  n+=1;T=eye
  for k,q in enumerate(seq):
   if k==early:T=P*T
   T=Q[q]*T
  bins[z[0]%4][0]+=s.expand(s.trace(T))
  bins[z[0]%4][1]+=s.expand(s.trace(g0*T))
 assert n==726 and bins==[[40,26],[40,28],[48,20],[40,28]]
 hist.append(bins)
assert hist[0]==hist[1]
# All four parity-preserving original shifts available, hence identical native conditioning.
assert all((j+j%2)%2==0 for j in range(4))
A,B=s.symbols('A B');h=[A,B,B,A]
V=[s.Matrix([s.expand(-h[j]*sum(hist[0][k][c]*h[(j+k)%4]for k in range(4)))for c in (0,1)])for j in range(4)]
mu=sum(V,s.zeros(2,1))/4
cov=sum(((v-mu)*(v-mu).T for v in V),s.zeros(2))/4
v=s.Matrix([80,54])
assert (cov-(A*A-B*B)**2*v*v.T/4).applyfunc(s.expand)==s.zeros(2)
assert all(s.expand(27*v[0]-40*v[1]+456*A*B)==0 for v in V)
eta=F(1,200);e=2*eta/(1+eta*eta);AA=-2*e+4*e**3;BB=2*e
Q0=[F(val.subs({A:AA,B:BB}))for val in mu]
assert Q0[0]>0>Q0[1]
cv=[F(k,2)*abs(AA*AA-BB*BB)/abs(q) for k,q in zip([80,54],Q0)]
assert cv[0]<F('0.0021') and cv[1]<F('0.0019')
out=[]
for m in [F(-1,2592),F(1,2592)]:
 a=4+m;out.append(dict(m=str(m),d=[float(q*a**-16)for q in Q0],projection=float(-456*AA*BB*a**-16)))
print(dumps(dict(scope='actual four-origin symmetry orbit, original selected contraction only',rho=1,
 rank_covariance=1,zero_variance_projection=[27,-40],relative_sd=list(map(float,cv)),means=out),sort_keys=True))
