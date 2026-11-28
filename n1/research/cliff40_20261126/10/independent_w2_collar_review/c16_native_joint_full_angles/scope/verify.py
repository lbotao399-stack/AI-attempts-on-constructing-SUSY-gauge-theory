from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import json,csv
D=Path('ifleft74-tilt-tensor')
source=Path('native48_orbit_shell_sixth_interface89_exact.py').read_text()
exec(source[source.index('def add'):source.index('def raw')])
source=Path('ifleft74/verify.py').read_text()
exec(source[source.index('def pr('):source.index('A,B=rd')])
def rd(fn,id=None):
 a={}
 for lab,l,u,*v in csv.reader(open(fn)):
  if id is not None:assert Q(l)==Q(u)==id
  x=tuple(map(Q,v));assert len(x)==12
  a[lab]=[tuple(x[i:i+2]) for i in range(0,12,2)]
 return a
def common(a,b):
 z=max(a[0],b[0]),min(a[1],b[1]);assert z[0]<=z[1];return z
def ul(x):
 b=10**12;z=x*b;r=-((-z.numerator)//z.denominator)
 s='-' if r<0 else '';p,q=divmod(abs(r),b)
 return f'{s}{p}.{q:012}'
def bounds(A):
 zz,xx,yy,diag=[A[x] for x in ('z','x','y','diag')]
 off=sub(diag,mul(add(zz,xx),(Q(1,2),)*2))
 Gersh=max(xx[1]+max(map(abs,off)),zz[1]+max(map(abs,off)),yy[1])
 return off,Gersh
R={}
for id in (0,1,2):
 a,b=[rd(D/f'raw{id}-{n}.csv',id) for n in (125,131)]
 assert set(a)==set(b)=={'z','x','y','diag'}
 J={k:[common(x,y) for x,y in zip(a[k],b[k])] for k in a}
 Z=J['z'][0];K=J['z'][1]
 for k,v in J.items():common(Z,v[0]);common(K,v[1])
 if id==0:
  for n in (125,131):
   direct=rd(Path(f'ifleft74-nonaxial/direct{n}.csv'))['perpendicular']
   for x,y in zip(J['z'],direct):common(x,y)
 A={k:pr([pad(x,Z[0]*Q('1e-9')) for x in v])['log_kss'] for k,v in J.items()}
 O,U=bounds(A)
 # Add generic physical closing-mode correction after computing the
 # approximate Q tensor. Uniform earlier error applies to every n.
 physical=U+Q('.00115')
 assert physical<0
 R[id]=dict(finite_diag={k:list(map(float,v)) for k,v in A.items()},offdiag_zx=list(map(float,O)),uniform_all_source_upper=ul(physical))
 print(id,R[id])
p=dict(scope='native restricted 8-odd cycle, all source axes, three p2 xz directions, unchanged radials and 66 held',result=R)
(D/'verified.json').write_text(json.dumps(p,indent=2)+'\n')
