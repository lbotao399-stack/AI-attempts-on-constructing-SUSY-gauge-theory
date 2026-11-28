from fractions import Fraction as F
from itertools import combinations_with_replacement
from collections import Counter
from math import factorial,prod
from decimal import Decimal
from ising_interval import Directed
D=Directed();pt=D.point
N=36;V=N**4
P=F(314159265358979323846,10**20); B=2**52
cos=[F(1)]
for j in range(1,18):
 x=2*P*j/N
 y=sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(13))
 cos.append(F(-(-y.numerator*B//y.denominator),B))
cos += [F(-1)]
S=0;count=0
for ii in combinations_with_replacement(range(19),4):
 mul=24//prod(factorial(n) for n in Counter(ii).values())*prod(1 if i in (0,18) else 2 for i in ii)
 count+=mul
 den=4-sum(cos[i] for i in ii)
 if not any(ii): continue
 assert den>0
 v=F(mul,V)/den
 S+=-(-v.numerator*B//v.denominator)
gstar=F(S,B)
assert count==V and gstar<F(310,1000)
def lg(z,k=150):
 r=F(z-1,z+1);p=2*sum(r**(2*j+1)/F(2*j+1) for j in range(k))
 return p,p+2*r**(2*k+1)/((2*k+1)*(1-r*r))
beta=D.interval(tuple(8*(a+b) for a,b in zip(lg(2),lg(3))))
r=F(267,2000);h=F(127,1000)
c=(1-r*r)/(1+r*r);s=2*r/(1+r*r)
c4=8*c**4-8*c**2+1
assert c4>0 and c4*c4+h*h*(1-c4*c4)<F(1,4)
cost=1-c4+20*(1-c)
q0=D.mul(pt(h),D.exp(D.neg(D.mul(beta,pt(cost)))))
floor=[]
K=279936
for m in (F(1,2592),F(1,2**18),F(1,2**20),F(1,2**21)):
 g=gstar+1/(m*V)
 Fp=(1+g*2*s)**16
 t=D.div(q0,pt(Fp));q=D.div(t,D.add(pt(1),t))
 bound=K*F(q.lo)-F(K*(K-1),2)*F(q.lo)**2
 floor.append(bound)
 print(dict(m_floor=str(m),g=float(g),local_pf_loss=float(Fp), uniform_block=float(q.lo),full_WPf_bad_sector_lower=float(bound)))
assert floor[0]>F(888,10**7) and floor[1]>F(302,10**7) and floor[2]>F(169,10**8) and floor[3]>F(704,10**10)
print('all nonzero modes of actual N36 scalar diagonal certified; gstar',float(gstar),'cost',float(cost))
from itertools import product
NN=6
def sh(x,i,k=1):
 a=list(x);a[i]=(a[i]+k)%NN;return tuple(a)
def e(x,i,j):return {(x,i),(x,j),(sh(x,i),j),(sh(x,j),i)}
sel=[x for x in product(range(NN),repeat=4) if (x[1]+2*x[2]-3*((x[0]+x[3])%2))%6==0]
seen=set()
for x in sel:
 star=e(x,1,2);f=set()
 for y,mu in star:
  for nu in set(range(4))-{mu}:
   i,j=sorted((mu,nu))
   for z in (y,sh(y,nu,-1)):
    key=(z,i,j)
    assert (y,mu) in e(*key)
    f.add(key)
 assert len(f)==21 and [len(e(*key)&star) for key in f].count(1)==20
 assert not seen & f
 seen|=f
assert len(sel)==NN**4//6 and K==V//6
print('native modulo-6 packing',len(sel),K,'4-link plaquette blocks; every touched face uniquely owned')
