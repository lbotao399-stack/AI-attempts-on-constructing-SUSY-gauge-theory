from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json
exec(Path('e07_odd_q21_rules.py').read_text().split('# The actual common nonaxial')[0])
edge=lambda z:(tuple(z[0]),z[1])
mk=[edge(z)for z in PORT['true_marked_plaquette']]
assert mk[0]==q
sgm=[1,1,-1,-1]
qps=[]
for p in PORT['unmarked_wilson_plaquettes']:
 w=[edge(z)for z in p['physical_ordered_links']]
 if q in w:qps.append((w,p['orientations']))
assert len(qps)==5
ext=sorted((set(mk)|set().union(*(set(w)for w,_ in qps)))-{q})
print('true q-active group has 5 unmarked plaquettes, three reparam faces, actual unique spectators',len(ext))
J=[tuple(F(i==j)for i in range(4))for j in (1,2,3)]
Q=[tuple(F(i==j)for i in range(4))for j in range(4)]
zero=(F(0),)*4
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def dual(tuple_fields):
 a,d=I,zero
 for b,e in tuple_fields:
  a,d=mul(a,b),add(mul(a,e),mul(d,b))
 return a,d
def pair(c,e,s,j,case):
 v=native(c,Q[0],case);c1=mul(J[j],v)if c==e else zero
 return (v,c1) if s>0 else (cj(v),cj(c1))
def allm(e,j,w,case):
 rr,dr=dual(pair(c,e,s,j,case)for c,s in zip(mk[1:],sgm[1:]))
 assert rr==I
 qp,dqp=mul(w,cj(rr)),mul(w,cj(dr))
 ans=0
 for a,sg in qps:
  vals=[]
  for c,s in zip(a,sg):
   z=(qp,dqp) if s>0 else (cj(qp),cj(dqp))
   vals.append(z if c==q else pair(c,e,s,j,case))
  ans+=8*dual(vals)[1][0]
 return ans
C={e:[[allm(e,j,w,1)for w in Q]for j in range(3)]for e in ext}
assert all(C[e][j][h]==allm(e,j,Q[h],2)for e in ext for j in range(3)for h in range(4))
assert C[probe][0]==b
# Separate finite exact rational anchor controls, all 54 spectator tangents, moving real marked chart.
def raw(e,j,w,case,t):
 inc=((1-t*t)/(1+t*t),*(2*t*x/(1+t*t)for x in J[j][1:]))
 def f(c,s,v):
  zz= v if c==q else native(c,Q[0],case)
  if c==e:zz=mul(inc,zz)
  return zz if s>0 else cj(zz)
 a=I
 for c,s in zip(mk[1:],sgm[1:]):a=mul(a,f(c,s,Q[0]))
 qx=mul(w,cj(a));k=F(0)
 for ww,ss in qps:
  z=I
  for c,s in zip(ww,ss):z=mul(z,f(c,s,qx))
  k+=8*z[0]
 return k
w=(F(1,2),)*4; tau=F('1e-6'); em=F(0)
for e in ext:
 for j in range(3):
  proper=sum(t*x for t,x in zip(C[e][j],w))
  audit=(raw(e,j,w,2,tau)-raw(e,j,w,2,-tau))/(4*tau)
  em=max(em,abs(proper-audit))
assert em<F('1e-8')
print('all actual 54 literal spectator iσ tangent insertions validated on exact native rational Cayley control; maximum quotient discrepancy',float(em))
# Group moments package contract. x,y,z,w of every genuinely active link.
names=['p','q','r','s','t','u','v','W','J']
payload={'common_moment_schema':[[a,j]for a in names for j in range(4)],'computed_global_group':'q','q_five_unmarked':qps,'marked_active_word':mk,'chart_orientations':sgm,'spectators':[[e,[[str(t)for t in r]for r in C[e]]] for e in ext]}
Path('e07_qgroup_ordered_coeff.json').write_text(json.dumps(payload,indent=2))
print('exact group Wilson linear new coefficients; separate fixed-Q derivative only; marked chart moves q but not H')
