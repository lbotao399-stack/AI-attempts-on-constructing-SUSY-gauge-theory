from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json
exec(Path('e07_odd_q21_rules.py').read_text().split('# The actual common nonaxial')[0])
edge=lambda z:(tuple(z[0]),z[1])
p=((2,0,0,0),3)
ps=[]
for row in PORT['unmarked_wilson_plaquettes']:
 w=[edge(z)for z in row['physical_ordered_links']]
 if p in w:ps.append((w,row['orientations']))
assert len(ps)==6
mk={edge(z)for z in PORT['true_marked_plaquette']}
ext=sorted(set().union(*(set(w)for w,_ in ps))-{p})
assert not(set(ext)&mk) and len(ext)==18
J=[tuple(F(i==j)for i in range(4))for j in (1,2,3)]
Q=[tuple(F(i==j)for i in range(4))for j in range(4)]
zero=(F(0),)*4
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def val(wq,e,j,t=F(0),der=False):
 inc=((1-t*t)/(1+t*t),*(2*t*x/(1+t*t)for x in J[j][1:]))
 ans=F(0)
 for steps,signs in ps:
  o,d=I,zero
  for l,s in zip(steps,signs):
   x=wq if l==p else native(l,Q[0],2)
   dx=mul(J[j],x)if l==e else zero
   if l==e:x=mul(inc,x)
   if s<0:x,dx=cj(x),cj(dx)
   o,d=mul(o,x),add(mul(d,x),mul(o,dx))
  ans+=8*(d[0]if der else o[0])
 return ans
C=[[e,[[val(x,e,j,der=True)for x in Q]for j in range(3)]]for e in ext]
wq=(F(1,2),)*4
tau=F('1e-6')
err=max(abs(sum(u*v for u,v in zip(row,wq))-(val(wq,e,j,tau)-val(wq,e,j,-tau))/(4*tau))for e,M in C for j,row in enumerate(M))
assert err<F('1e-8')
print('p unmarked complete t2 6 literal roles, 18 spectators, 54 two-sided exact Cayley differences, worst',float(err))
Path('e07_pgroup_ordered_coeff.json').write_text(json.dumps(dict(physical_p=p,ordered_words=ps,spectators=[[e,[[str(z)for z in row]for row in M]]for e,M in C]),indent=2))
