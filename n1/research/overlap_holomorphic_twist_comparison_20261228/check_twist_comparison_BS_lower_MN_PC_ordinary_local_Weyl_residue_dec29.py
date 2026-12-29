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
cases=[
 ('M1',[(1,xx,xx,(M,)),(-1,xx,yy,(N,))],[(3,()),(3,()),(2,(N,N))]),
 ('M2',[(1,xx,yy,(M,)),(-1,yy,yy,(N,))],[(3,()),(3,(M,)),(2,(N,))]),
 ('N1',[(1,xx,zz,()),(-1,yy,uu,())],[(3,()),(3,()),(2,(N,N))]),
 ('N2',[(1,xx,vv,()),(-1,yy,zz,())],[(3,()),(3,(M,)),(2,(N,))]),
 ('PC',[(1,uu,vv,()),(-1,zz,zz,())],[(3,()),(3,(M,)),(2,(N,N))])]
from itertools import permutations
def D(p,vs):return s.prod(I*p.dot(n if a==N else m) for a in vs)

want=[-s.Rational(4,3),s.Rational(6),-s.Rational(8,3),s.Rational(2),s.Rational(4,3)]
for ix,(name,PT,targets) in enumerate(cases):
 vals=[]
 for dc,ec,fc in permutations(range(3)):
  dirs=[pn if x[0]==2 else pm for x in targets];slots=[x[0] for x in targets]
  d,e=len(targets[dc][1]),len(targets[ec][1]);p=k+u*dirs[dc];ell=v*dirs[ec];b0=s.Matrix([a[0,slots[ec]] for a in G]);response=I*gam(p)*gam(b0)
  num=0
  for co,X,Y,cv in PT:
   for hit in [0,1]:
    hard=[X,Y][hit];spec=[X,Y][1-hit]
    if spec!=targets[fc]:continue
    num+=2*co*response[hard[0],slots[dc]]*D(p,hard[1])*D(-k+ell,cv)
  den=sum((-2*u*k.dot(dirs[dc]))**j for j in range(d+1))
  jet=s.expand(num*den).coeff(u,d).coeff(v,e)*(-I)**(d+e)
  vals.append(avg(jet))
 print(name,vals,sum(vals))
 assert sum(vals)==want[ix]
print('PASS lower exact local Weyl residues cancel held UV/soft')
