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
dirs=[pm,pm,pn];slots=[3,3,2]
def D(p,vs):return s.prod(I*p.dot(n if a==N else m) for a in vs)
K=k.dot(k);Z=4*gam(k)*gam(k.dot(n)*m-k.dot(m)*n)
assert all(s.expand(x)==0 for x in Z[:2,:2]-s.Matrix([[0,0],[8*K,0]]))
print('PASS exact same-dual upper current curvature contact')
# actual residual color epsilon[D,C,e] is minus curvature-connector color
from itertools import product
for hit in [0,1]:
 for dd,ee,ff in permutations(range(3)):
  sg=par([ee,dd,ff] if hit==0 else [ee,ff,dd]);color=0
  for A,C,DD in product(range(3),repeat=3):
   pc=eps(A,ff,DD) if hit==0 else eps(ff,A,DD)
   color+=pc*eps(DD,C,ee)*eps(A,C,dd)*sg
  assert color==1
print('PASS residual color12')
Htot=s.Poly(0,*k)
vals=[]
for d,e,f in permutations(range(3)):
 p=k+u*dirs[d];ell=v*dirs[e];b0=s.Matrix([a[0,slots[e]] for a in G]);response=I*gam(p)*gam(b0)
 num=0
 for co,X,Y,cv in PT:
  for hit in [0,1]:
   hard=[X,Y][hit];spec=[X,Y][1-hit]
   if spec!=targets[f]:continue
   num+=2*s.Rational(co.numerator,co.denominator)*response[hard[0],slots[d]]*D(p,hard[1])*D(-k+ell,cv)
 den=sum((-2*u*k.dot(dirs[d]))**j for j in range(d+1))
 jet=s.expand(num*den).coeff(u,d).coeff(v,e)*(-I)**(d+e)
 Htot+=s.Poly(jet,*k);av=avg(jet);vals.append(av)
 print(d,e,f,av,flush=True)
print('total',sum(vals),'factor',s.factor(s.rem(Htot.as_expr(),k.dot(k)-1,k[3])))
assert vals==[0,0,0,s.Rational(1,3),-s.Rational(1,9),-s.Rational(1,9)] and sum(vals)==s.Rational(1,9)
print('PASS exact covariant current residual angular contact')
