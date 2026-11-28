import csv
from fractions import Fraction as Q
from pathlib import Path
from math import comb,factorial as fac
P=Path('ifleft74-cycle5/product'); C=Path('ifleft74-loop2/continuum')
s=(C/'prepare-curve.py').read_text()
exec(s[s.index('v=Path('):s.index('L=')])
s=Path('ifleft74-p2bivar/prepare.py').read_text()
exec(s[s.index('def H('):s.index('rad=')].replace('f(', 'fac('))
H_old=H
def H_new(u):
 a=[(3*u)**j/fac(j) for j in range(49)]
 t=(sum(a),sum(j*x for j,x in enumerate(a)))
 return mulk(mulk(t,F(10+6*u)),F(50+14*u))
B=rd(P/'cross.csv',0)
def restore(row,dual,d):
 h,hk=dual
 out=[sc(x,h/d) for x in row]
 for j in (1,3,5):out[j]=add(out[j],sc(row[j-1],hk/d))
 return out
def h1(u):
 r=[(3*u)**j/fac(j) for j in range(49)]
 return mulk((sum(r),sum(j*x for j,x in enumerate(r))),F(50+14*u))
significant=0
for tag,v,t,f in [('lo',Q(-3,5),Q(1,2),P/'low.csv'),('hi',Q(3,5),Q(2),P/'high.csv'),('mid',Q(-3,5),Q(1,2),P/'mid.csv')]:
 R=rd(f,0)
 assert len(R)==sum(k.startswith(tag+'-') for k in B)
 for k,z in R.items():
  val=restore(B[tag+'-'+k],H_new(v) if tag=='mid' else h1(v),(1+t*t)**(24 if tag=='mid' else 72))
  for x,y in zip(val,z):common(x,y);significant+=1
 print(tag,'all native independent marginal intervals',6*len(R))
assert significant==6*(2*49*13*4+145*13*4)
