from fractions import Fraction as F
from itertools import permutations,combinations,combinations_with_replacement
from math import comb,factorial,prod,isqrt
import numpy as np
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 12
D=1<<40;Q=1<<44
orb={(3,2,1,0):16,(3,2,0,0):8,(3,1,1,1):-48,(3,1,1,0):-16,(3,1,0,0):-12,(3,0,0,0):12,(2,2,2,0):-96,(2,2,1,1):-96,(2,2,1,0):128,(2,2,0,0):-88,(2,1,1,1):312,(2,1,1,0):-192,(2,1,0,0):76,(2,0,0,0):-12,(1,1,1,1):-480,(1,1,1,0):240,(1,1,0,0):-56}
coef=np.zeros((4,4,4,4),dtype=object)
for k,v in orb.items():
 for m in set(permutations(k)):coef[m]=v
assert sum(v!=0 for v in coef.flat)==139 and sum(abs(v) for v in coef.flat)==10368
# Independent exact polynomial expansion; table is 3 times the six-pair average.
zero=(0,0,0,0)
def const(a):return {zero:a}
def var(i):
 e=[0]*4;e[i]=1;return {tuple(e):1}
def add(*p):
 out={}
 for a in p:
  for k,v in a.items():out[k]=out.get(k,0)+v
 return {k:v for k,v in out.items() if v}
def mul(*p):
 out=const(1)
 for a in p:
  tt={}
  for k,v in out.items():
   for l,u in a.items():
    n=tuple(x+y for x,y in zip(k,l));tt[n]=tt.get(n,0)+v*u
  out={k:v for k,v in tt.items() if v}
 return out
def sc(n,p):return {k:n*v for k,v in p.items() if n*v}
x=[var(i) for i in range(4)];c=[add(const(1),sc(-2,t))for t in x];d=[add(const(1),sc(-1,t))for t in x];a=[sc(4,mul(x[i],d[i]))for i in range(4)];w=add(const(-1),sc(2,add(*x)))
B={}
for i,j in combinations(range(4),2):
 k,l=[r for r in range(4)if r not in (i,j)]
 wc=mul(w,c[i],c[j])
 B=add(B,sc(-1,mul(d[i],a[j],add(mul(c[i],add(a[j],a[k],a[l])),mul(c[j],a[i]),sc(-1,wc)))),sc(-1,mul(d[j],a[i],add(mul(c[i],a[j]),mul(c[j],add(a[i],a[k],a[l])),sc(-1,wc)))),sc(-1,mul(wc,add(mul(d[k],a[l]),mul(d[l],a[k])))))
assert all(coef[k]*2==v for k,v in B.items()) and len(B)==139
assert min(sum(k)for k in B)==2
def atanb(a):
 r=F(1,a);v=sum((-1)**j*r**(2*j+1)/F(2*j+1) for j in range(40))
 return v,v+r**81/F(81)
b5=atanb(5);b239=atanb(239);pilo=16*b5[0]-4*b239[1];pihi=16*b5[1]-4*b239[0]
def cosb(x):
 v=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(32))
 return v,v+x**64/factorial(64)
def ceil(a,b):return -((-a)//b)
xx=[]
for i in range(N+1):
 if i==0:xx.append((0,0));continue
 if i==N:xx.append((D,D));continue
 lo=(1-cosb(pilo*i/N)[1])/2;hi=(1-cosb(pihi*i/N)[0])/2
 xx.append((lo.numerator*D//lo.denominator,ceil(hi.numerator*D,hi.denominator)))
def trans(l,h):
 return np.array([[sum(comb(j,k)*l**(j-k)*(h-l)**k*comb(i,k)*(3//comb(3,k))*D**(3-j) for k in range(min(i,j)+1))for j in range(4)]for i in range(4)],dtype=object)
T=[trans(xx[i][0],xx[i+1][1]) for i in range(N)]
DENB=3*(3*D**3)**4
assert DENB==243*D**12
def den(x,upper):
 om2=D*D+8*sum(x[i]*x[j] for i,j in combinations(range(4),2));o=isqrt(om2)
 if upper and o*o<om2:o+=1
 w=2*sum(x)-D;H=4*sum(x)
 return 2*o**3*(o+D)*(o+w)*H
def transform(arr,t,ax):
 return np.moveaxis((t@np.moveaxis(arr,ax,0).reshape((4,-1))).reshape((4,)*4),0,ax)
U=0;numcells=0;origin=False
for inds in combinations_with_replacement(range(N),4):
 l=[xx[i][0] for i in inds];h=[xx[i+1][1] for i in inds]
 p=coef
 for ax,i in enumerate(inds):p=transform(p,T[i],ax)
 hi=max(p.flat)
 dl,dh=den(l,False),den(h,True)
 if dl==0:
  assert inds==(0,0,0,0) and hi<=0,(inds,hi)
  up=0;origin=True
 else:
  dd=(dl if hi>0 else dh)
  up=ceil(hi*D**6*Q,DENB*dd)
 mult=24//prod(factorial(inds.count(i)) for i in set(inds))
 U+=mult*up;numcells+=mult
assert origin and numcells==N**4
print('E1 exact symmetric integral upper',N,F(U,Q*N**4),float(F(U,Q*N**4)),'<0?',U<0,flush=True)
assert U<0
