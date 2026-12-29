import sympy as s
I=s.I
Z=s.zeros(2);Id2=s.eye(2)
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
G=[Z.row_join(-I*a).col_join((I*a).row_join(Z)) for a in sig]+[Z.row_join(Id2).col_join(Id2.row_join(Z))]
n=s.Matrix([-I,-1,0,0]);m=s.Matrix([0,0,I,-1]);pn=s.Matrix([I/2,-s.Rational(1,2),0,0]);pm=s.Matrix([0,0,-I/2,-s.Rational(1,2)])
k=s.Matrix(s.symbols('k0:4'));u,v=s.symbols('u v')
def gam(x):return sum((a*b for a,b in zip(x,G)),s.zeros(4))
def avg(f):
 z=0
 for e,c in s.Poly(s.expand(f),*k).terms():
  if any(x%2 for x in e):continue
  den=s.prod(4+2*j for j in range(sum(e)//2))
  num=s.prod(s.factorial2(x-1) if x else 1 for x in e)
  z+=c*num/den
 return s.simplify(z)
sn=k.dot(n);sm=k.dot(m); cN=-I*sn;cM=-I*sm;vg=-I*(sn*m-sm*n)
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
N,M=4,5;xx=(2,());yy=(3,());uu=(2,(N,));zz=(3,(N,));vv=(3,(M,))
PT=[(-F(1,12),xx,xx,(M,M)),(F(1,6),xx,yy,(N,M)),(-F(1,12),yy,yy,(N,N)),(-F(1,6),xx,vv,(N,)),(F(1,6),xx,zz,(M,)),(F(1,6),yy,zz,(N,)),(-F(1,6),yy,uu,(M,))]
targets=[(3,()),(3,(M,)),(2,(N,N))]
def eps(a,b,c):return 0 if len({a,b,c})!=3 else (-1)**sum(x>y for x,y in [(a,b),(a,c),(b,c)])
def par(a):return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])

from itertools import permutations
a=S= s.symbols('a',real=True) # interior translation parameter
dirs=[pm,pm,pn];slots=[3,3,2]
def D(p,vs):return s.prod(I*p.dot(n if aa==N else m) for aa in vs)
tot=0; HT=s.S(0);fluxes=[]
for d,e,f in permutations(range(3)):
 ks=k+a*v*dirs[e];p=ks+u*dirs[d];cur=-ks+v*dirs[e]
 vgnum=-I*(ks.dot(n)*m-ks.dot(m)*n)
 response=I*gam(p)*gam(vgnum)
 num=0
 for co,X,Y,cv in PT:
  for hit in [0,1]:
   hard=[X,Y][hit];spec=[X,Y][1-hit]
   if spec!=targets[f]:continue
   num+= -s.Rational(co.numerator,co.denominator)*response[hard[0],slots[d]]*D(p,hard[1])*D(cur,cv)
 A=2*a*v*k.dot(dirs[e]);B=A+2*u*k.dot(dirs[d])
 den=sum((-A)**j for j in range(d+e+1))*sum((-B)**j for j in range(d+e+1))
 jet=s.expand(num*den).coeff(u,d).coeff(v,e)*(-2*I)*(-I)**(d+e)*dirs[e].dot(k)
 ans=s.integrate(avg(jet),(a,0,1));tot+=ans;fluxes.append(ans)
 V=s.Poly(s.integrate(s.expand(num*den).coeff(u,d).coeff(v,e)*(-2*I)*(-I)**(d+e),(a,0,1)),*k)
 for ex,z in V.terms():
  mon=z*s.prod(k[j]**ex[j] for j in range(4));HT+=sum(dirs[e][j]*s.diff(mon,k[j]) for j in range(4))-(3+sum(ex))*dirs[e].dot(k)*mon
 print(d,e,f,'sphere flux / area',ans,flush=True)
print('combined flux / area',s.simplify(tot))
print('HT average',avg(HT));print('HT factor mod sphere',s.factor(s.rem(s.expand(HT),k.dot(k)-1,k[3])))
print('plane swap rem',s.rem(s.expand(HT+HT.subs(dict(zip(k,[k[2],k[3],k[0],k[1]])),simultaneous=True)),k.dot(k)-1,k[3]))
A=k[0]**2+k[1]**2;B=k[2]**2+k[3]**2
assert fluxes==[0,-s.Rational(1,36),0,-s.Rational(1,36),s.Rational(1,36),s.Rational(1,36)]
assert tot==0
assert s.rem(s.expand(HT+4*(2*A-1)*(8*A*B-1)/3),k.dot(k)-1,k[3])==0
print('PASS exact combined translation zero flux and plane-swap leading kernel')
