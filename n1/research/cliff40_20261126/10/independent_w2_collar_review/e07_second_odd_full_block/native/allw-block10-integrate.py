import json,itertools
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from collections import defaultdict
from functools import lru_cache
from math import factorial,comb
from check import haar
j=Path('allw-block10-join.py')
assert sha256(j.read_bytes()).hexdigest()=='6649261696d3d6734e901cdbd25e329e6c9865d1fa11a56587f913cfb1205bbb'
inputs={'allw-block10.jsonl':'d1e45961051f45fb7fad400396cc68e52d5ebc152f8d43a112b61d6289dd9d20','allw-block10-result.json':'e07af2d658dfb1f3fda11e958711907574799017f2cbe90b00f1576cfeda0a24'}
for k,v in inputs.items():assert sha256(Path(k).read_bytes()).hexdigest()==v
txt=j.read_text(); stop=txt.rindex('def pred(p,z,t):')
exec(compile(txt[:stop],str(j),'exec'),globals())
prior=json.loads(Path('allw-block10-result.json').read_text())
# Directed signed fixed point, not a machine precision quadrature.
BITS=160;S=1<<BITS
def fl(a):return a.numerator*S//a.denominator
def fc(a):return -fl(-a)
def interval(u,v=None):
 if v is None:v=u
 return fl(F(u)),fc(F(v))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def si(a,n):
 if n>=0:return a[0]*n,a[1]*n
 return a[1]*n,a[0]*n
def mm(a,b):
 xs=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1])
 return min(xs)//S,-(-max(xs)//S)
def toI(x):return I(F(x[0],S),F(x[1],S))
@lru_cache(None)
def raw(t,k):
 a=sum(F(t**j,factorial(j))*haar(k+j) for j in range(186))
 tail=F(t**186,factorial(186))/(1-F(t,187))
 return a,a+tail
@lru_cache(None)
def radial(t,k,h):
 L=H=F(0)
 for r in range(h+1):
  f=(-1)**r*comb(h,r);a,b=raw(t,k+2*r)
  L+=min(a*f,b*f);H+=max(a*f,b*f)
 d,e=raw(t,0)
 z=(L/d,L/e,H/d,H/e)
 return interval(min(z),max(z))
@lru_cache(None)
def ab(t,k,j,h):
 assert not j%2
 p=j//2
 b=sum(F((-1)**v*comb(h,v),2*p+2*v+1) for v in range(h+1))
 assert b>0
 return mm(interval(b),radial(t,k,h+p))
@lru_cache(None)
def azimuth(p,q):
 assert p%2==q%2==0
 a,b=p//2,q//2
 return interval(F(factorial(2*a)*factorial(2*b),4**(a+b)*factorial(a)*factorial(b)*factorial(a+b)))
FAC=[factorial(i) for i in range(21)]
expansions=[defaultdict(list) for _ in range(21)]
for n in range(21):
 for a in range(n+1):
  for b in range(n-a+1):
   for c in range(n-a-b+1):
    for d in range(n-a-b-c+1):
     for e in range(1,n-a-b-c-d+1,2):
      f=n-a-b-c-d-e
      # 6 terms xy,ab,ay,-xb,c,-d with z and t placement as in physical u.
      key=((b+c)%2,(b+d)%2,f%2)
      coeff=(-1)**(d+f)*FAC[n]//prod(FAC[x] for x in [a,b,c,d,e,f])
      expansions[n][key].append((a,b,c,d,e,f,coeff))
def integrate_pow(e,u,n):
 i,j,k,l,m=e
 out=(0,0)
 for a,b,cc,d,v,f,c in expansions[n][j%2,l%2,m%2]:
  h=(1+v+m+f)//2
  j1=j+b+cc;l1=l+b+d
  wt=cc+d+f
  assert not (j1%2 or l1%2 or wt%2)
  k0=radial(40,u+a+b+v,wt//2)
  k1=ab(24,i+a+d,j1,h)
  k2=ab(40,k+a+cc,l1,h)
  prod0=mm(mm(k0,k1),mm(k2,azimuth(1+v,m+f)))
  out=add(out,si(prod0,c))
 return out
lam=[]
for n in range(21):
 a,b=Ib(n+1,8)
 lam.append(interval(a*F(n+1,4),b*F(n+1,4)))
mat=[[[None for e in E] for u in [0,2,4]] for n in range(21)]
for a,u in enumerate([0,2,4]):
 for b,e in enumerate(E):
  ps=[integrate_pow(e,u,n) for n in range(21)]
  assert ps[0]==(0,0)
  for n in range(21):
   weight=(0,0)
   for j in range(n//2+1):
    l=n-2*j
    weight=add(weight,si(ps[l],(-1)**j*2**l*comb(n-j,j)))
   mat[n][a][b]=mm(weight,lam[n])
# Compose moment linear functionals with exact stored inverse before interval
# multiplication by the native rows. Avoid multiplying one worst width 88 times.
def combine(which):
 v=[[(0,0) for e in E] for u in [0,2,4]]
 for mode in which:
  for a in range(3):
   for b in range(len(E)):v[a][b]=add(v[a][b],mat[mode][a][b])
 allres=I(0); ne=F(0); row_norm=F(0); data_half=F(0)
 for a in range(3):
  J=[toI(x) for x in v[a]]
  R=[sum((J[i]*I(row[j]) for i,row in enumerate(B)),I(0)) for j in range(len(E))]
  allres=allres+sum((x*y for x,y in zip(R,Y[a])),I(0))
  ne+=rad[a]*sum(map(maxab,J))
  row_norm+=sum(map(maxab,R))
  data_half+=sum(maxab(x)*(y.h-y.l)/2 for x,y in zip(R,Y[a]))
 return I(allres.l-ne,allres.h+ne),ne,row_norm,data_half
per=[]; S0=I(0)
for n in range(21):
 C,NR,nn,nh=combine([n])
 S0=S0+C
 if n==1:
  A=[F(q) for q in prior['physical_n1_only']]
  assert max(C.l,A[0])<=min(C.h,A[1])
 per.append(dict(n=n,display=[float(C.l),float(C.h)],direct_input_radius_cap_display=float(nh),inverse_repair_radius_display=float(NR)))
tail=F(prior['uniform_abs_N20_tail_exact'])
C,NR,norm,nh=combine(range(21));D2,DR,Dn,Dh=combine(range(2,21))
assert max(S0.l,C.l)<=min(S0.h,C.h)
full=I(C.l-tail,C.h+tail)
# Same fixed-exterior unmarked denominator: full w bare integration by exact
# scalar character averages and the proved full four-link Pf/reference cap.
p=Path('broad-pf.json')
assert sha256(p.read_bytes()).hexdigest()=='8712eb7643f9a0ef4b3976e261787914740c41329648c15fb74cb46d070a3c91'
pc=F(json.loads(p.read_text())['uniform_Pf_ratio_upper'])
d0,d1=Ib(1,24);e0,e1=Ib(1,40)
bareL=bareH=F(0)
for n in range(43):
 a,b=Ib(n+1,8);c,d=Ib(n+1,24);e,f=Ib(n+1,40)
 p0=F((n+1)**2,4)
 bareL+=p0*a*c*e*e/(d1*e1*e1)
 bareH+=p0*b*d*f*f/(d0*e0*e0)
bareH+=2*F(44**2*4**44,4*factorial(44))
den_upper=pc*bareH
assert bareL>0

assert full.l>0 or full.h<0
otherp=Path('allw-block11-integrate.json')
assert sha256(otherp.read_bytes()).hexdigest()=='f72a5f7f69d43388f04ac3c9d33501f136c73295adcaa369bb64c2782384d0da'
a0,b0=map(F,json.loads(otherp.read_text())['full_harmonic_exact'])
H=I(full.l+a0,full.h+b0)
out=dict(status='FULL_ORIGINAL_ONE_C_ODD_AXIS_EVEN_BLOCK_ALL_HARMONICS_NOT_G4',
 elementary_exact_interval_bits=BITS,finite_harmonic_cut=20,
 shared_face='q dot (w s), original beta8',complete_physical_block_only='c-odd axis-even, 132 nonzero-eligible coefficients',
 exact_normalization='bare independent q24 s40 r32 w40; no full signed Z',
 finite_n2_to_n20_exact=[str(D2.l),str(D2.h)],finite_n2_to_n20_display=[float(D2.l),float(D2.h)],
 finite_n0_to_n20_exact=[str(C.l),str(C.h)],finite_n0_to_n20_display=[float(C.l),float(C.h)],
 full_harmonic_exact=[str(full.l),str(full.h)],full_harmonic_display=[float(full.l),float(full.h)],
 certified_tail_bound_exact=str(tail),certified_tail_bound_display=float(tail),
 row_linear_functional_l1_cap_display=float(norm),neumann_repair_radius_display=float(NR),direct_native_uncertainty_radius_display=float(nh),
 per_harmonic=per,
 direct_total_vs_separate_sum_overlap=True,
 same_law_bare_full_q_s_w_heat_display=[float(bareL),float(bareH)],
 same_law_unmarked_fibre_denominator_upper_display=float(den_upper),
 same_law_positive_block_normalized_lower_display=float(full.l/den_upper),
 sum_two_c_odd_blocks_raw_exact=[str(H.l),str(H.h)],
 sum_two_c_odd_blocks_raw_display=[float(H.l),float(H.h)],
 sum_two_c_odd_blocks_positive_fibre_normalized_lower_display=float(H.l/den_upper),
 sum_two_c_odd_blocks_known_coefficients=220,
 claim='strict sign only of this completed parity block; other 578 coefficients and whole thermal sign unresolved')
print(json.dumps(out))
