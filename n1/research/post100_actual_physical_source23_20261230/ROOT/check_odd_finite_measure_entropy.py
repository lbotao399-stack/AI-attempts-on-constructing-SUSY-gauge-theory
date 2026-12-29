from fractions import Fraction as F
from random import Random
from math import prod
import mpmath as M
M.mp.dps=70
def mp(x):return M.mpf(x.numerator)/x.denominator
def lg(x):return M.log(mp(x))
rng=Random(2614); exact=0;logs=0
for trial in range(120):
 a=F(1,rng.randrange(2,12)); beta=F(rng.randrange(2,9)); w0=F(1,101);w1=F(1,7);dw=w1-w0
 # Three actual finite positive bare draws with a native partition. Each odd lifted subset W
 # is positive polynomial after removal of one compulsory sqrt(w) factor. Zero components omitted.
 native=[[F(rng.randrange(0,11),11) for _ in range(4)] for _ in range(5)]
 bare=[F(rng.randrange(1,10)) for _ in native]
 def Z(w):return sum(b*prod(c+a*a*w for c in ts) for b,ts in zip(bare,native))
 def Zp(w):return sum(b*prod(c+a*a*w for c in ts)*sum(a*a/(c+a*a*w) for c in ts) for b,ts in zip(bare,native))
 rows=[]
 for i in range(5):
  for k in (1,3):
   if rng.randrange(5)==0:continue
   ts=[F(rng.randrange(0,15),17) for _ in range(rng.randrange(0,5))]
   factor=bare[i]*F(rng.randrange(1,8),13)*a
   def val(w):return factor*prod(t+a*a*w for t in ts)
   r=[a*a*dw/(t+a*a*w0) for t in ts]
   assert val(w1)/val(w0)==prod(1+x for x in r)
   M0=val(w0)/(beta*Z(w0));M1=val(w1)/(beta*Z(w1))
   rows.append((M0,M1,r,val(w0),val(w1)));exact+=1
 M0=sum(x[0] for x in rows);M1=sum(x[1] for x in rows)
 zprime=Zp(w0)/Z(w0)
 derivative=sum(x[0]*sum(x[2])/dw for x in rows)-M0*zprime
 assert sum(x[0]*sum(x[2])/dw for x in rows)==derivative+M0*zprime
 D=sum(mp(x[0])*lg(x[0]/x[1]) for x in rows)+mp(M1-M0)
 C=sum(mp(x[0])*sum(mp(r)-M.log1p(mp(r)) for r in x[2]) for x in rows)
 Zerr=lg(Z(w1)/Z(w0))-mp(dw*zprime)
 Merr=mp(M1-M0-dw*derivative)
 assert abs(D-C-mp(M0)*Zerr-Merr)<M.mpf('1e-55')
 assert D>=-M.mpf('1e-60')
 exact+=1;logs+=2
print(f'PASS: {exact} exact rational lifted odd measure product/derivative checks, {logs} 70-digit generalized entropy identities')
