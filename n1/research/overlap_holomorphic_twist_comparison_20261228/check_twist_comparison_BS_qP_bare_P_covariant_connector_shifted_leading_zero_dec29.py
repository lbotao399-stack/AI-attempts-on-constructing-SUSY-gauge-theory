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
from itertools import product,permutations
from collections import defaultdict
N,M=4,5;xx=(2,());yy=(3,());uu=(2,(N,));zz=(3,(N,));vv=(3,(M,))
PT=[(-F(1,12),xx,xx,(M,M)),(F(1,6),xx,yy,(N,M)),(-F(1,12),yy,yy,(N,N)),(-F(1,6),xx,vv,(N,)),(F(1,6),xx,zz,(M,)),(F(1,6),yy,zz,(N,)),(-F(1,6),yy,uu,(M,))]
targets=[(3,()),(3,(M,)),(2,(N,N))]
def eps(a,b,c):return 0 if len({a,b,c})!=3 else (-1)**sum(x>y for x,y in [(a,b),(a,c),(b,c)])
def par(a):return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
rows=defaultdict(F)
for co,X,Y,curv in PT:
 for hit in [0,1]:
  hard=[X,Y][hit];spec=[X,Y][1-hit]
  for f,target in enumerate(targets):
   for d,e in product(range(3),repeat=2):
    if len({d,e,f})!=3:continue
    sg=par([e,d,f] if hit==0 else [e,f,d])
    Q0=s.Matrix(s.symbols('Q0:4'));P0=k+Q0;den0=P0.dot(P0)
for mark in ['hard','spec','curv']:
     if mark!='spec' and spec!=target:continue
     if mark=='spec' and (not spec[1] or spec[0]!=target[0]):continue
     if mark=='hard' and not hard[1]:continue
     c=0
     for A,B,D,C in product(range(3),repeat=4):
      pc=eps(A,B,D) if hit==0 else eps(B,A,D)
      if mark=='hard':
       if B==f:c+=pc*eps(A,e,C)*eps(C,D,d)*sg
      elif mark=='spec':
       if C==D:c+=pc*eps(B,e,f)*eps(A,D,d)*sg
      else:
       if B==f:c+=pc*eps(D,e,C)*eps(A,C,d)*sg
     rows[mark,hard,spec,curv,d,e,f]+=co*c
rows={k:v for k,v in rows.items() if v}

dirs=[pm,pm,pn];slots=[3,3,2];vals=[]
def D(p,vs):return s.prod(I*p.dot(n if a==N else m) for a in vs)
def con(v,b):return b.dot(n if v==N else m)
def vary(p,l,vs,b):
 seqs=[vs] if len(vs)<2 or vs[0]==vs[1] else [vs,vs[::-1]]
 return sum(D(p+l,vs[:j])*con(v,b)*D(p,vs[j+1:]) for vs in seqs for j,v in enumerate(vs))/len(seqs)
for mark in ['hard','spec','curv']:
 H=0
 for d,e,f in permutations(range(3)):
  p=P0+u*dirs[d];ell=v*dirs[e]
  response=I*gam(p)*gam(vg);b=s.Matrix([a[1,slots[e]] for a in G])
  num=0
  for (mk,hard,spec,cv,Dd,E,Ff),w in rows.items():
   if mk!=mark or (d,e,f)!=(Dd,E,Ff):continue
   resp=response[hard[0],slots[d]]
   if mark=='hard': z=con(hard[1][0],b)*D(-k,cv)
   elif mark=='spec': z=con(spec[1][0],b)*D(-k,cv)*D(p,hard[1]) if f==0 else 0
   else:z=vary(-k,ell,cv,b)*D(p,hard[1])
   num+=resp*z*s.Rational(w.numerator,w.denominator)
  den=sum((-2*u*P0.dot(dirs[d]))**j*den0**(2-j) for j in range(d+1))
  jet=s.expand(num*den).coeff(u,d).coeff(v,e)*(-I)**(d+e)
  assert s.expand(jet)==0,(mark,d,e,f,s.factor(jet))
  H+=jet
 print(mark,'all shifted leading numerator jets zero',flush=True)
 vals.append(H)
print('PASS exact shifted AP connector no marginal kernel')
