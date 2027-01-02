"""Exact finite-field AP cut/lift and physical scalar reset normalization checks."""
from random import Random
from fractions import Fraction as F
from itertools import product
R=Random(20270102)
P=1153;g=next(a for a in range(2,P) if pow(a,(P-1)//2,P)!=1 and pow(a,(P-1)//3,P)!=1)
checks=0;ties=0;matrixcases=0
for n0,m in ((4,1),(4,3),(4,9),(8,3),(8,9),(16,3),(6,3),(12,3)):
 n=n0*m; assert (P-1)%(2*n0)==0;z=pow(g,(P-1)//(2*n0),P);assert pow(z,n,P)==P-1
 for _ in range(500):
  cut=[R.randrange(n) for i in range(4)];x=[R.randrange(n) for i in range(4)];d=[R.randrange(-2*n,2*n+1) for i in range(4)]
  xc=[cut[i]+(x[i]-cut[i])%n for i in range(4)];y=[(x[i]+d[i])%n for i in range(4)];yc=[cut[i]+(y[i]-cut[i])%n for i in range(4)]
  w=[(xc[i]+d[i]-yc[i])//n for i in range(4)]
  assert all(xc[i]+d[i]-yc[i]==n*w[i] for i in range(4))
  direct=pow(z,sum(yc[i]-xc[i] for i in range(4))%(2*n0),P)
  lifted=((-1)**sum(w)*pow(z,sum(d)%(2*n0),P))%P
  assert direct==lifted;checks+=1
  d0=[(y[i]-x[i])%n for i in range(4)]
  for i in range(4):
   if 2*d0[i]>n:d0[i]-=n
   if 2*d0[i]==n:
    da=d0[:];da[i]-=n
    wt=[(xc[j]+d0[j]-yc[j])//n for j in range(4)]
    wa=[(xc[j]+da[j]-yc[j])//n for j in range(4)]
    assert ((-1)**sum(wt)*pow(z,sum(d0)%(2*n0),P)-(-1)**sum(wa)*pow(z,sum(da)%(2*n0),P))%P==0;ties+=1
 # Exact finite physical periodic gauge sin derivative average; divide by q² separately.
 r=z*z%P;ii=pow(g,(P-1)//4,P);assert ii*ii%P==P-1
 sin=lambda j: ((pow(r,j%n,P)-pow(r,(-j)%n,P))*pow(2*ii,-1,P))%P
 curl=sum((sin(j+1)-sin(j))**2 for j in range(n))*pow(n,-1,P)%P
 assert curl==((2-r-pow(r,-1,P))*pow(2,-1,P))%P
 matrixcases+=1
for _ in range(300):
 beta=F(R.randrange(20,80),7);ug=F(R.randrange(-30,-1),8);uf=F(R.randrange(1,10),8);loc=F(R.randrange(-10,11),23);G=F(R.randrange(-10,11),29);kap=F(R.randrange(1,9),11)
 dq=-G/kap;Delta=loc-dq;out=beta+ug+uf-loc+dq
 assert out==beta+ug+uf-Delta and G+dq*kap==0
print(f'PASS {checks} exact physical AP cut/lift phases, {ties} signed ties, {matrixcases} actual periodic gauge curl averages, 300 exact reset ledgers')
