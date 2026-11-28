from fractions import Fraction as Q
from math import comb,factorial as fac
from pathlib import Path
from hashlib import sha256
import csv,json
D=Path('ifleft74-loop2/continuum')
v=Path('ifleft74-tilt-tensor/verify.py').read_text()
exec(v[v.index('source='):v.index('R={}')])
v=Path('ifleft74-p2bivar/prepare.py').read_text()
exec(v[v.index('def scale('):v.index('rad=')].replace('f(', 'fac('))
v=Path('ifleft74-nonaxial/verify.py').read_text()
exec(v[v.index('def plus('):v.index('def lp(')])
exec(v[v.index('def pm('):v.index('raw=')])
v=Path('ifleft74-p2bivar/prepare.py').read_text()
exec(v[v.index('def dd('):v.index('Qscale=')])
L=('z','x','y','diag'); N=144
A,B=[rd(D/f'curve{n}.csv',0) for n in (145,151)]
assert set(A)==set(B)=={f'{i}-{k}' for i in range(N+1) for k in L}
C={k:[common(x,y) for x,y in zip(A[k],B[k])] for k in A}
def h1(u):
 b=[(3*u)**j/fac(j) for j in range(49)]
 return mulk((sum(b),sum(j*x for j,x in enumerate(b))),F(50+14*u))
def norm_raw(q,t,u):
 h,hk=h1(u);H=(1+t*t)**72
 p=[sc(a,h/H) for a in q]
 for i in (1,3,5):p[i]=add(p[i],sc(q[i-1],hk/H))
 return p
for m,t in [(-1,Q(1,2)),(0,Q(1)),(1,Q(2))]:
 x=(t-Q(1,2))/Q(3,2);u=Q(3*m,5)
 for n in (145,151):
  R=rd(D/f'fwd{m}-{n}.csv',0)
  for k in L:
   p=norm_raw([pv([C[f'{i}-{k}'][a] for i in range(145)],x) for a in range(6)],t,u)
   assert all(common(a,b) for a,b in zip(p,R[k]))
print('all 3 actual forward p1 radial witnesses, both rules, all six raw slots matched')
Dr=[Q(1)]
for _ in range(72):Dr=mpoly(Dr,[Q(5,4),Q(2),Q(5)])
Q0=Q(10**90);hull=[]
for i in range(N+1):
 Z=C[f'{i}-z'][0];K=C[f'{i}-z'][1]
 for k in L:Z=common(Z,C[f'{i}-{k}'][0]);K=common(K,C[f'{i}-{k}'][1])
 for k in L:C[f'{i}-{k}'][:2]=Z,K
 hull.append(div(Z,(Q0*Dr[i],)*2))
low,high=min(a[0] for a in hull),max(a[1] for a in hull)
assert low>0
records=[]
for k in L:
 for j in range(6):
  for i in range(N+1):
   v=pad(div(C[f'{i}-{k}'][j],(Q0,Q0)),Q('1.01e-9')*high*Dr[i])
   records.append(f'{dd(v[0],False)} {dd(v[1],True)}')
(D/'curve-gate.txt').write_text('\n'.join(records)+'\n')
g=dict(denominator_has_positive_coefficients=True,live_partition_hull=list(map(float,(low,high))),three_forward_anchors_all_jets=True,all_raw_overlap=True,sha={str(q):sha256(q.read_bytes()).hexdigest() for q in [Path('ifleft74-p1radial/curve.cpp'),D/'curve145.csv',D/'curve151.csv',D/'curve-gate.txt']})
(D/'curve-prepared.json').write_text(json.dumps(g,indent=2)+'\n');print(g)
