import runpy,sys,contextlib,io,json
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from functools import lru_cache
from math import factorial,isqrt
from opposite import Ib
from check import moments
f=Path('broad-pf.py')
assert sha256(f.read_bytes()).hexdigest()=='3048c242aaff2774a8eb3d3239042f6684cc2791b63ba2a9e1729f836a06316c'
a=sys.argv[1:];sys.argv=[str(f)]+a
with contextlib.redirect_stdout(io.StringIO()):c=runpy.run_path(str(f),run_name='__main__')
K=c['K'];I,lo,ol,sqr=c['I'],c['lo'],c['ol'],c['sqr']
L=[[K[3*i][3*j] for j in range(16)] for i in range(16)]
from mpmath import iv
def cconj(z):return iv.mpc(z.real,-z.imag)
def sqrtup(x):
 B=1<<132
 return F(isqrt((x.numerator*B*B+x.denominator-1)//x.denominator)+1,B)
G=[[sum((cconj(L[k][i])*L[k][j] for k in range(16)),iv.mpc(0)) for j in range(16)] for i in range(16)]
l2=sqrtup(max(sum(sqrtup(ol(sqr(z))) for z in row) for row in G))
nu=2*l2
assert nu<1
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def mul(x,y):
 t=[a*b for a in x for b in y]
 return min(t),max(t)
def scale(x,a):return mul(x,(a,a))
@lru_cache(None)
def chi(n,t):
 if n==0:return F(1),F(1)
 a,b=Ib(n+1,t);c,d=Ib(1,t)
 return F(n+1)*a/d,F(n+1)*b/c
@lru_cache(None)
def chiM(n,t):
 if n==0:return plus((F(3,4),F(3,4)),scale(chi(2,t),-F(1,4)))
 z=plus(scale(chi(n,t),F(1,2)),scale(chi(n+2,t),-F(1,4)))
 return plus(z,scale(chi(n-2,t),-F(1,4))) if n>=2 else z
tail=2*F(44**2*4**44,4*factorial(44))
def heat(j=None):
 H=(F(0),F(0))
 for n in range(43):
  a,b=Ib(n+1,8);x=(a/(4*(n+1)),b/(4*(n+1)))
  for k,t in enumerate((24,40,40)):x=mul(x,(chiM if j==k else chi)(n,t))
  H=plus(H,x)
 return H[0]-tail,H[1]+tail
bare=heat()
results=[]
for j in range(3):
 a,b=heat(j)
 results.append((4*a/bare[1],4*b/bare[0]))
r=4*(1-moments(32)[2,0].h),4*(1-moments(32)[2,0].l)
T=[results[0],results[1],r,results[2]]
E_lo_cost=F(0);E_hi_cost=F(0);amax=F(0)
for i in range(16):
 sr=sum((sqr(z) for z in L[i]),I(0))
 k_lo=lo(L[i][i].real);k_hi=ol(L[i][i].real);su=ol(sr)
 E_lo_cost+=max(F(0),(-k_lo+su/(1-nu))/2)*T[i//4][1]
 pos=max(F(0),(k_hi+su)/2)
 E_hi_cost+=pos*T[i//4][1];amax+=4*pos
assert E_lo_cost<1 and amax<1
Dlo=bare[0]*(1-E_lo_cost)
Dhi=bare[1]*(1+E_hi_cost/(1-amax))
assert 0<Dlo<Dhi
def outup(x,lower=False):
 P=1<<110;n=x.numerator*P;d=x.denominator
 return F(n//d if lower else (n+d-1)//d,P)
Z=[outup(Dlo,True),outup(Dhi)]
print(json.dumps(dict(status='STRICT_SAME_PHYSCIAL_FULL_W_UNMARKED_FIBRE_RANGE',
 full_original_48_port_K2_upper_display=float(l2),trace_log_neumann_upper_display=float(nu),
 true_bare_link_trace_means_display=[[float(x) for x in v] for v in T],true_native_unmarked_denominator_interval_exact=list(map(str,Z)),
 true_native_unmarked_denominator_interval_display=list(map(float,Z)),prior_same_fibre_upper=1658.539,
 scope='fixed original centre outside all q,s,r,w integrated; box density-match can transport')))
