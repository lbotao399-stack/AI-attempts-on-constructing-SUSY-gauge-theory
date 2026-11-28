from fractions import Fraction as F
from math import factorial,isqrt
from functools import lru_cache

from itertools import product
from pathlib import Path
from hashlib import sha256
import argparse,json
p=argparse.ArgumentParser();p.add_argument('prior',type=Path);p.add_argument('native',type=Path);a=p.parse_args()
d=a.prior.read_bytes();assert sha256(d).hexdigest()=='6fec407fea1b43b1c195f23b526f7595990ba0cd92e0f23e8ffc9942264b9940'
assert json.loads(d)['raw_polynomial_degrees']==[5,4,5]
r=json.loads(a.native.read_text())
assert r['status']=='FLOATING_NUMERICAL_LOCAL_ONLY' and r['actual_central_defect_staples']==[24,40,32]
assert r['port_rank']==36 and r['support_sites']==22
@lru_cache(None)

def Ib(n,t):
 a=F(t,2)
 lo=sum(a**(n+2*j)/(factorial(n+j)*factorial(j)) for j in range(101))
 return lo,lo+a**(n+202)/F(factorial(101)*factorial(n+101))/(1-a*a/F(102*(n+102)))
def cu(n,x):
 a,b=F(1),2*x
 if not n:return a
 for i in range(2,n+1):a,b=b,2*x*b-a
 return b
xx=F(-19,20)
lo=hi=F(0)
for n in range(13):
 c=F(n+1,4)*cu(n,xx);a,b=Ib(n+1,8)
 lo+=min(c*a,c*b);hi+=max(c*a,c*b)
assert hi< -F(7,100)
# Exact tilted overlap moment shrink at actual physical t24/t40.
def rootup(x):
 B=2**128
 return F(isqrt((x.numerator*B*B+x.denominator-1)//x.denominator)+1,B)
def normcap(t,k,n):
 den=Ib(1,t)[0]
 return rootup(sum((F(l+1)*Ib(l+1,t)[1]/den)**2 for l in range(max(0,n-k),n+k+1)))
tail=F(11,4)**64 * F(4**81,factorial(81))
assert tail<F(1,10**43)
F12=sum(Ib(n+1,8)[1]/4*normcap(24,5,n)*normcap(40,4,n) for n in range(13,80))+tail
F8=F12+sum(Ib(n+1,8)[1]/4*normcap(24,5,n)*normcap(40,4,n) for n in range(9,13))
assert F12<F(3,100) and F8<20
eta=F(353,1620000)
assert F(1,8)-eta>F(1,9) and F(1,2)-eta>F(1,3)
assert F(3,100)*F(25,10**5)<F(76,10**7)
assert sum((6-j)*(5-j) for j in range(5))==70
print(json.dumps(dict(K12_negative_at_rational_dot=['-19/20',float(lo),float(hi)],actual_tilted_spectral_tail_times_weighted_coefficient_L1={'N8':float(F8),'N12':float(F12)},true_N12_finite_pair_nodes=576,verified_local_sign=False,global_signed_denominator_obligation='integral original outside prefactor*certified coefficient-L1/Zs')))
