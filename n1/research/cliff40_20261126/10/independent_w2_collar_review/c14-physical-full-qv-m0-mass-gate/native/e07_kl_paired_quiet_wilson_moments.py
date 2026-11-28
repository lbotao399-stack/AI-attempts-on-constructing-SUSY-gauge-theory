from flint import arb,ctx
from functools import cache
from fractions import Fraction as F
from math import comb,factorial
from pathlib import Path
from hashlib import sha256
import json
ctx.prec=512;ctx.threads=1
A=lambda z:arb(z.numerator)/z.denominator if isinstance(z,F) else arb(z)
def e(a):
 m,p=map(int,a.man_exp());return (int(m<0),abs(m),p,abs(m).bit_length())
def enc(z):return [e(z.lower()),e(z.upper())]
d=F(1,2000000);cut=1-d
z40=arb(40);z48=arb(48);E40=(-z40).exp();E48=(-z48).exp()
@cache
def HaarExp(t,j,k):
 if j<-1:return -HaarExp(t,-j-2,k)
 if j==-1:return arb(0)
 if k:return (HaarExp(t,j-1,k-1)+HaarExp(t,j+1,k-1))/2
 z=arb(t)
 return (-z).exp()*(z.bessel_i(j)-z.bessel_i(j+2))
@cache
def full(i,k):
 return sum((-1)**j*comb(k,j)*HaarExp(40,0,i+2*j)for j in range(k+1))
def mul(a,b):
 s=[F(0)]*(len(a)+len(b)-1)
 for j,x in enumerate(a):
  for i,y in enumerate(b):s[i+j]+=x*y
 return s
def pick(i,h):
 return [comb(i,j)*(-h)**j for j in range(i+1)]
l=18
@cache
def cap(t,i,k):
 # a=1-d*u; 2/pi sqrt(1-a²) da, u∈[0,1]. Both signed powers
 # of a are positive on this cap. Integrate finite exact polynomial
 # against u^(k+1/2); rigorously enclose both analytic series tails.
 g=[F(1)]
 for j in range(1,l+1):g.append(g[-1]*(F(1,2)-j+1)/j*(-d/2))
 h=[(-t*d)**j/F(factorial(j)) for j in range(l+1)]
 cf=mul(mul(pick(i,d),pick(k,d/2)),mul(g,h))
 val=sum(c/F(j+k+F(3,2)) for j,c in enumerate(cf))
 dg=(d/2)**(l+1)/(1-d/2)
 dh=(t*d)**(l+1)/factorial(l+1)/(1-t*d/(l+2))
 # True polynomial factors ≤1; sqrt/exponential partial sums ≤2.
 err=2*(dg+dh)
 scale=2/arb.pi()*A(d)*A(2*d).sqrt()*A((2*d)**k)
 return scale*(A(val)+arb(0,A(err)))
@cache
def rad(i,k,exclude):
 f=full(i,k)
 return f-cap(40,i,k) if exclude else f
J=108
T=A(F(8**(J+1),factorial(J+1)))/(1-A(F(8,J+2)))
assert T<arb('1e-69')
@cache
def rw(r):return (-arb(8)).exp()*A(F(8**r,factorial(r)))
def M(i,j,k,exclude=True):
 ss=arb(0)
 for r in range(J+1):
  t=arb(0)
  for l in range(k%2,r+1,2):
   h=(k+l)//2
   t+=rad(i+r-l,h,exclude)*rad(j+r-l,h,False)*comb(r,l)/(k+l+1)
  ss+=rw(r)*t
 return ss+arb(0,T)
basis=[(i,j,k)for k in range(5)for i in range(k%2,5-k,2)for j in range(k%2,5-k,2)]
assert len(basis)==19 and len(set(basis))==19
W={xyz:M(*xyz)for xyz in basis}
m=W[(0,0,0)]; c=W[(0,0,2)]
old=HaarExp(48,0,0)-cap(48,0,0)
full_new=M(0,0,0,False)
old_full=HaarExp(48,0,0)
print('true paired Wilson (Q outside .001) mass',m)
print('mass ratio to original separated Q, Q2 fixed I',m/old)
print('new removed mass fraction',(full_new-m)/full_new,'old removed mass fraction',(old_full-old)/old_full)
print('normalized positive invisible bridge z^2',c/m)
assert m.lower()>0 and c.lower()>0
p=Path(__file__)
out=dict(scope='true two native neighboring temporal quiet links, Q outside original .001, Q2 full, actual exp8 shared Wilson bridge; Pf/source NOT averaged',W={str(t):enc(a) for t,a in W.items()},M=enc(m),gain=enc(m/old),null_moment=enc(c/m),q_cap_new=enc((full_new-m)/full_new),q_cap_old=enc((old_full-old)/old_full),tail=enc(T),code_sha=sha256(p.read_bytes()).hexdigest())
Path('e07_kl_paired_quiet_wilson_moments.json').write_text(json.dumps(out,indent=2)+'\n')
