from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
from decimal import Decimal as D,localcontext
from math import factorial,comb
from functools import lru_cache
from scipy.optimize import linprog
import numpy as np,json
PORT=json.loads(Path('e07_outer_anisotropic_ports.json').read_text())
q=((5,0,0,0),0); probe=((5,0,0,0),1)
this=[]
for pla in PORT['unmarked_wilson_plaquettes']:
 e=[(tuple(z),a)for z,a in pla['physical_ordered_links']]
 if probe in e:this.append((e,pla['orientations']))
assert len(this)==1 and q in this[0][0];assert probe not in [(tuple(z),a)for z,a in PORT['true_marked_plaquette']]
eps=F(1,200)
cc=(1-eps*eps)/(1+eps*eps);ss=2*eps/(1+eps*eps)
I=(F(1),F(0),F(0),F(0));X=(cc,ss,0,0);Y=(cc,0,ss,0);Xm=(cc,-ss,0,0)
def mul(x,y):
 return (x[0]*y[0]-sum(x[i]*y[i]for i in (1,2,3)),*(x[0]*y[i]+y[0]*x[i]+x[1+i%3]*y[1+(i+1)%3]-x[1+(i+1)%3]*y[1+i%3]for i in (1,2,3)))
def cj(x):return (x[0],*(-v for v in x[1:]))
def native(e,Q,case):
 z,a=e
 return Q if e==q else (I if a in (0,3) else (Y if a==2 else (Xm if z[0]==case or e==probe else X)))
# d/dθ under actual original left exp(θ e_1), not doubling under a Cayley parameter.
def angle_coeff(case):
 out=[]
 for d in range(4):
  Q=tuple(F(k==d)for k in range(4));u=I
  e,s=this[0]
  for j,sg in zip(e,s):
   v=native(j,Q,case)
   if j==probe:v=mul((F(0),F(1),F(0),F(0)),v)
   if sg==-1:v=cj(v) # derivative of the literal unit-quaternion conjugate / inverse step
   u=mul(u,v)
  out.append(8*u[0])
 return out
b=angle_coeff(1); assert b==angle_coeff(2) and b[2:]==[0,0]
print('actual derivative physical Wilson word',this,'probe',probe,'delta ell_W coeffs',b,list(map(float,b)))
# The actual common nonaxial old q weight Wsep=e^(ac*x+ad*y-40).
ac=8*(4+cc*cc-ss*ss); ad=-16*cc*ss
def an(q):return D(q.numerator)/D(q.denominator)
from e07_retained_bin_budget import bins
with localcontext() as ctx:
 ctx.prec=80
 @lru_cache(None)
 def hm(n,b,s):
  if n<0:return D(0)
  x=an(b); k=n+1;t=(x/2)**k/D(factorial(k));z=t
  for j in range(1,201):t*=x*x/(4*j*(j+k));z+=t
  assert abs(t)<D('1e-170')
  return D(2*k)/x*D(-s).exp()*z
 @lru_cache(None)
 def xxn(n,a,b,s):
  if n<0:return D(0)
  if a==0:return hm(n,b,s)
  return (xxn(n+1,a-1,b,s)+xxn(n-1,a-1,b,s))/2
 w0=hm(0,F(8),8)
 @lru_cache(None)
 def xx(i,tag):
  if tag==0:return xxn(0,i,ac+8,48)
  return w0*sum(D(n+1)*an(sum(v)/2)*xxn(n,i,ac,40) for n,v in bins.items())
 def mom(i,j,tag):
  m=D(0); p=D(1)
  for a in range(19):
   if (a+j)%2==0:
    k=(a+j)//2
    m+=p*sum((-1)**s*D(comb(k,s))*xx(i+2*s,tag) for s in range(k+1))/(2*k+1)
   p*=an(ad)/(a+1)
  return F(m)
 atoms=[(i,n-i)for n in range(6)for i in range(n,-1,-1)]
 mt=[list(map(lambda a:mom(*a,tag),atoms))for tag in (1,0)]
 err=F('2e-26')
 # Transverse Taylor uniformly and radial hard-repair beyond n=144.
 assert 2*F('.321')**19/factorial(19)<F('1e-26')
 # Total power<=23, so high n has Bessel order>=123. ∥raw H∥_2 <.019.
 rtail=32*123*F(20)**123/factorial(123)/(1-F(20,123))
 assert rtail<F('1e-32')
# Independently match root existing 9 even moments on q from its archived analytic computation.
existing=Path('e07_seam_nonaxial_pair_1.txt').read_text().splitlines()
for line in existing:
 if line.startswith('weighted moments ('):
  import re
  i,j,x,y=line.replace('(','').replace(')','').replace(',','').split()[2:]
  k=atoms.index((int(i),int(j))); assert abs(mt[0][k]-F(x))<F('1e-60') and abs(mt[1][k]-F(y))<F('1e-60')
def solve_nodes(at,mom,rad,negx):
 qa=[(F(i,8),F(j,8))for i in range(-8 if negx else 0,9)for j in range(-8,9)if i*i+j*j<=64]
 n=len(at);mat=np.array([[float(x**i*y**j)for x,y in qa]for i,j in at]); fac=max(map(abs,mom))
 fit=linprog(np.ones(2*len(qa)),A_eq=np.c_[mat,-mat],b_eq=np.array([float(x/fac)for x in mom]),bounds=(0,None),method='highs')
 assert fit.success
 ix=np.flatnonzero(abs(fit.x[:len(qa)]-fit.x[len(qa):])>1e-10)
 assert len(ix)==n,(len(ix),n)
 qa=[qa[i]for i in ix]
 v=[[x**i*y**j for x,y in qa]+[F(r==k)for k in range(n)]for r,(i,j) in enumerate(at)]
 for i in range(n):
  j=next(j for j in range(i,n)if v[j][i]);v[i],v[j]=v[j],v[i]
  z=v[i][i];v[i]=[x/z for x in v[i]]
  for j in range(n):
   if i!=j:
    z=v[j][i];v[j]=[x-z*y for x,y in zip(v[j],v[i])]
 inv=[z[n:]for z in v]
 w=[sum(x*y for x,y in zip(k,mom))for k in inv]
 r=[rad*sum(map(abs,k))for k in inv]
 assert all(sum(z*x**i*y**j for z,(x,y) in zip(w,qa))==m for (i,j),m in zip(at,mom))
 return dict(points=[[str(x),str(y)]for x,y in qa],weights=list(map(str,w)),radii=list(map(str,r)),tv_upper=str(sum(map(abs,w))+sum(r)))
even=[(i,j)for i,j in atoms if (i+j)%2==0]
evenm=[mt[0][atoms.index(a)]for a in even]
dm=[b[0]*mt[0][atoms.index((i+1,j))]+b[1]*mt[0][atoms.index((i,j+1))] for i,j in even]
rules={
 'odd21':solve_nodes(atoms,mt[0],err,True),
 'even9':solve_nodes(even,evenm,err,False),
 'derivative9':solve_nodes(even,dm,err*(abs(b[0])+abs(b[1])),False)
}
for k,v in rules.items():print(k,len(v['points']),'cert TV',float(F(v['tv_upper'])), 'nodes',v['points'])
Path('e07_odd_q21_rules.json').write_text(json.dumps(dict(rules=rules,atoms=atoms,moments=[list(map(str,m))for m in mt],wilson_derivative=list(map(str,b))),indent=2))
