"""True fixed-b conditional q product cubature (7x4, original positive tilt)."""
from pathlib import Path
from hashlib import sha256
from functools import lru_cache
from fractions import Fraction as F
from math import comb,factorial
from mpmath import iv
import json
iv.dps=65
b0=F('1554882761638409977861646896369513213338696976159404988975/1583668106054930404056247815234319994712480746072612267473');a=F('300573231834309946835534312164162578676945642581129166848/1583668106054930404056247815234319994712480746072612267473');ax=F(24)+40*b0;ay=40*a;T2=ax*ax+ay*ay
p=Path('fifth-spin2-unit-k2-tight-radial.py')
assert sha256(p.read_bytes()).hexdigest()=='4120fa087275996bc9bc660cb7ba0c0eefcaf300e74049c00ac8dff69f24f4b5'
s=p.read_text()
i=s.index('@lru_cache(None)')
exec(compile(s[:i],str(p),'exec'),globals())
def h(k):return F(0) if k%2 else F(comb(k,k//2),(k//2+1)*4**(k//2))
@lru_cache(None)
def tilt(_unused,n):
 # odd raw moments divided by norm t. The common t cancels abscissa.
 p=n%2;N=153
 v=sum(T2**j*h(n+2*j+p)/factorial(2*j+p) for j in range(N))
 rem=T2**N/factorial(2*N+p)/(1-T2/((2*N+p+1)*(2*N+p+2)))
 return I(v,v+rem)
src=Path('fifth-spin2-unit-k1-radial-design.py').read_text().replace('from check import I,tilt','').replace('2**37','2**105')
exec(compile(src[:src.index('print(json.dumps')],'q128-directed','exec'),globals())
raw=make(0,1,4)
def v(x):
 x=F(x);return iv.mpf(x.numerator)/x.denominator
def vi(a):
 lo,hi=map(F,a);return v(lo)+iv.mpf([0,1])*v(hi-lo)
def exact(z):
 def p(x):
  sg,m,e,_=x;return str((-1 if sg else 1)*F(m)*F(2)**e)
 return list(map(p,z._mpi_))
def glp(x):return 429*x**7-693*x**5+315*x**3-35*x
def gld(x):return (3003*x**6-3465*x**4+945*x**2-35)/16
scan=[F(j,128)for j in range(-128,129)];rs=[]
for l,r in zip(scan,scan[1:]):
 if glp(l)==0:rs.append(v(l));continue
 if glp(l)*glp(r)>=0:continue
 while r-l>F(1,2**150):
  m=(l+r)/2
  if glp(m)*glp(l)>0:l=m
  else:r=m
 rs.append(vi((l,r)))
assert len(rs)==7
gs=[1/((1-x*x)*gld(x)**2)for x in rs]
for k in range(14):
 z=sum(w*x**k for w,x in zip(gs,rs));m=F(0)if k%2 else F(1,k+1);assert z.a<=v(m)<=z.b
t=iv.sqrt(v(T2));alpha=v(ax)/t;beta=v(ay)/t
groups=[]
for m,Z in enumerate(raw['nodes_squared_exact']):
 x=iv.sqrt(vi(Z));gx=vi(raw['unfolded_gauss_weights_exact'][m])*t/x
 qrows=[]
 for j,(g,wt) in enumerate(zip(rs,gs)):
  y=iv.sqrt(1-x*x)*g
  q0=alpha*x-beta*y;qp=beta*x+alpha*y;qvec=iv.sqrt(1-x*x-y*y)
  q=[q0,qvec,qp,v(0)]
  for z in q:assert -1<z.a<=z.b<1
  qrows.append(dict(id=j,q_exact=list(map(exact,q)),q_display=[float(z.mid)for z in q],weight_exact=exact(wt*gx),positive_weight_display=float((wt*gx).mid)))
 groups.append(dict(radial_index=m,positive_weight_exact=exact(gx),positive_weight_display=float(gx.mid),rows=qrows))
print(json.dumps(dict(status='TRUE_CONDITIONAL_Q_ODD_DISK_28_AT_HIGH95',b0=str(b0),q_axis_norm_sq=str(T2),groups=groups,
 conditional_q_effective_basis='center odd degree <=13 after exact w',all_native_q_rows_still_unmeasured=True)))
