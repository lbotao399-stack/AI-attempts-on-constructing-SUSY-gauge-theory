from fractions import Fraction as F
from itertools import product
from math import factorial,isqrt,ceil
import json
from collections import Counter
V=1296;E=5184;N=3889;fac=factorial(E)
G=F(141200561,467026560); D=10**12
def above(x):
 return F(isqrt(int(D*D*x))+1,D)
def below(x):
 return F(isqrt(int(D*D*x)),D)
def exp_bracket(N,D):
 # largest e with N/D<10^-e.
 lo,hi=0,25000
 while hi-lo>1:
  mid=(lo+hi)//2
  if N*10**mid<D:lo=mid
  else:hi=mid
 return lo
t=F(9,11)
assert 2*sum(t**(2*j+1)/(2*j+1) for j in range(40))>F(23,10)
assert 21**3888 <10**5141
sp=tuple(map(F,['0','1/2','3/2','2','3/2','1/2']))
lec=F(8660254,10**7); uec=F(8660255,10**7)
assert lec*lec<F(3,4)<uec*uec
ti=(1-uec,F(1),1+lec,1+lec,F(1),1-uec)
hist=Counter()
for v in product(ti,sp,sp,sp):
 z=2*sum(v)+2*sum(v[i]*v[j] for i in range(4) for j in range(i+1,4))
 hist[F(isqrt(int(10**12*z)),10**6)]+=1
out=[]
for beta,eta,r in [(0,F('0.0000504'),F('.2096')),(1,F('.0000471'),F('.2085')),(4,F('.00003855'),F('.2036')),(8,F('.00002995'),F('.1935'))]:
 a=below((1-2*eta)/V)-above(eta*G);s=above(2*eta)/a; delta=s/432
 q=(s+144*delta)**2;q=F(int(10**9*q)+1,10**9)
 M=int(16/delta**2)
 ep=exp_bracket(M**V*q.numerator**E,(4*q.denominator)**E*fac)
 sigma=F(1,2)-2*r/(1-r*r/4);gap=sigma*sigma/3-eta
 assert sigma>0 and gap>0 and r<F(1,4)
 L=F(21,100)*r**3
 norm=L**N
 for d,k in hist.items():norm*=max(gap,d-8*r-eta)**(6*k)
 A=6*N*F(3,10)*r*r
 cost=ceil(10*beta*A/23)
 # Upper integer power on inverse norm; positivity was bounded from below.
 ep_pos=exp_bracket(norm.numerator,norm.denominator)+1+cost
 assert norm*10**(ep_pos-cost)>1
 margin=ep-5141-ep_pos
 assert margin>=4
 out.append(dict(beta=beta,eta=str(eta),r=str(r),negative_upper=f'10^-{ep-5141}',
                 positive_lower=f'10^-{ep_pos}',negative_over_positive_upper=f'10^-{margin}',Jensen_cost=cost))
print(json.dumps(out,indent=2))
