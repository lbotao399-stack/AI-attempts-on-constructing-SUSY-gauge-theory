from pathlib import Path
from hashlib import sha256
import json
from fractions import Fraction as F
from math import factorial,isqrt
from functools import lru_cache
import check
assert sha256(Path('check.py').read_bytes()).hexdigest()=='4fdbd7028005dcace2e0a090544f55c56bec5b581b6b79c029d705ed68e45789'
p=Path('verified.json')
assert sha256(p.read_bytes()).hexdigest()=='ec0c6a0e2663a1b9163f2c2b1f311190831007cbefd66dbfa3d671acea72f681'
d=json.loads(p.read_text());L=F(d['result']['L_upper'])
from check import I, E, B, tilt, iv, cheb, comb
def moments(t,top):
 a=[tilt(t,k) for k in range(top+1)]
 return {(k,j):sum((a[k+2*s]*I((-1)**s*comb(j,s)) for s in range(j+1)),I(0)).div(a[0])
     for k in range(top+1) for j in range((top-k)//2+1)}
@lru_cache(None)
def Ib(n,t):
 a=F(t,2)
 lo=sum(a**(n+2*j)/(factorial(n+j)*factorial(j)) for j in range(101))
 return lo,lo+a**(n+202)/F(factorial(101)*factorial(n+101))/(1-a*a/F(102*(n+102)))
def ru(x):
 T=2**128
 return F(isqrt((x.numerator*T*T+x.denominator-1)//x.denominator)+1,T)
@lru_cache(None)
def overlap(t,k,n):
 den=Ib(1,t)[0]
 return ru(sum((F(l+1)*Ib(l+1,t)[1]/den)**2 for l in range(max(0,n-k),n+k+1)))
def evaluate(N):
 XX,YY=[moments(t,N+5) for t in [24,40]];K=[I(0) for _ in range(N+1)]
 for n in range(N+1):
  for j in range(n//2+1):
   k=n-2*j
   K[k]=K[k]+iv(n+1)*I((-1)**n*F((n+1)*cheb(n,j),4))
 J=[]
 for a,b,k in E:
  r=I(0)
  for l in range(N+1):
   for j in range(l+1):
    if (j+k)%2:continue
    v=(j+k)//2
    r=r+I(F(comb(l,j),2*v+1))*K[l]*XX[a+l-j,v]*YY[b+l-j,v]
  J.append(r)
 boxes=[I(F(a),F(b)) for a,b in d['certificate']['intervals']]
 co=[sum((I(x)*y for x,y in zip(row,boxes)),I(0)) for row in B]
 r=sum((x*y for x,y in zip(co,J)),I(0))
 tail=sum(Ib(n+1,8)[1]/4*overlap(24,5,n)*overlap(40,4,n) for n in range(N+1,80))+F(11,4)**64*F(4**81,factorial(81))
 assert E[0]==(0,0,0)
 Dlo,Dhi=J[0].l-tail,J[0].h+tail
 assert Dlo>0
 positive_quotient_lower=(r.l-tail*L)/Dhi
 return dict(angular_cut=N,bare_kernel_mean_display=[float(Dlo),float(Dhi)],strict_positive_quotient_lower_if_positive=float(positive_quotient_lower), display=[float(r.l-tail*L),float(r.h+tail*L)],tail_display=float(tail*L),exact=[str(r.l-tail*L),str(r.h+tail*L)])
if __name__=='__main__':
 # Native geometry establishes w=-I leaves D and sources unchanged, reverses exact shared exponential.
 print(json.dumps(dict(status='OPPOSITE_CENTER_ACTUAL_COMPLEMENT_FIXED_4TH_RAW_ONLY',results=[evaluate(N) for N in [16,24,32]])))
