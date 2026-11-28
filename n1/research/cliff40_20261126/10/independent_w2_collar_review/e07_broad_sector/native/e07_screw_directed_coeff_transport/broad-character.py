import contextlib,io,runpy,sys,json
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from math import factorial,isqrt
from hashlib import sha256
from opposite import Ib
argv=sys.argv[1:]
p=Path('broad-sector.py');assert sha256(p.read_bytes()).hexdigest()==argv[0]
sys.argv=[str(p)]+argv[1:]
with contextlib.redirect_stdout(io.StringIO()):c=runpy.run_path(str(p),run_name='__main__')
r=Path('broad-pf.json')
assert sha256(r.read_bytes()).hexdigest()==Path('broad-pf.pinned.sha256').read_text().strip()
pf=F(json.loads(r.read_text())['uniform_Pf_ratio_upper'])
assert pf<F(124,100)
N=42
# Character contraction of two radial tilts with the true shared third temporal/space face.
PF=[]
for n in range(N+1):
 u,v=Ib(n+1,8); x,y=Ib(n+1,24);z,w=Ib(n+1,40)
 d0,d1=Ib(1,24); e0,e1=Ib(1,40)
 PF.append((F(n+1,4)*u*x*z/(d1*e1),F(n+1,4)*v*y*w/(d0*e0)))
start=N+1
# for n>=43, term ratio of (n+1)^2 4^(n+1)/(n+1)! < 1/8;
# I-series extra factor <=1/(1-16/(n+2)) < 3/2, hence blanket 2.
assert F(4*(start+2),(start+1)**2)<F(1,8) and 1/(1-F(16,start+2))<F(8,5)
tail=2*F((start+1)**2*4**(start+1),4*factorial(start+1))
@lru_cache(None)
def bare(z):
 prev,val=F(0),F(1);lo=hi=F(0)
 for a,b in PF:
  lo+=min(a*val,b*val);hi+=max(a*val,b*val)
  prev,val=val,2*z*val-prev
 return lo-tail,hi+tail
assert bare(F(0))[0]<=c['Khi'] and bare(F(0))[1]>=c['A']['Klo']
def eneg(t):
 v=sum(t**n/factorial(n) for n in range(200))
 q=t**200/factorial(200)/(1-t/201)
 return 1/(v+q),1/v
# Both shell bounds use true Wilson scalar e^(40(z-1)); radial Haar common constant cancels.
from check import moments
def sqrtup(x):
 B=1<<128
 return F(isqrt((x.numerator*B*B+x.denominator-1)//x.denominator)+1,B)
a=moments(16)[2,0].l
Rvec=sqrtup(1-moments(32)[2,0].l)
Qvec=sqrtup((26-23*a)/27)
assert a>F(1,4)
assert Qvec<F(3,5) and Rvec<F(1,3)
Mabs=(c['m']*Qvec*Rvec+c['delta'])*pf/(1-c['R'])
Uw=pf/(1-c['R'])
# Integrate the proved positive-pole Taylor lower, not its worst endpoint value.
C=c['c']; h=F(1,16384); k=C['k']; m=C['m']; emp=C['emp']
ip=1/(1-2*h*k)
l1=8+40*h+12*ip*k
l2=48+6*(4*ip*k+(2*ip*k)**2)
M0=emp+2*h*ip*m;M1=2*ip**2*m;M2=(4*ip**2+16*k*ip**3)*m
Dh=C['DH']/(1-l1*h)
LP,outer_loss=C['outer'](M0,Dh,10)
D2half=Dh*((l1*l1+l2)*M0+2*l1*M1+M2)/2
Pbase=C['NL']-outer_loss
assert Pbase-D2half*h*h>0
positive_integral=(1-h*h/3)*(Pbase*h**3/3-D2half*h**5/5)
positive_Dintegral=C['DL']*(1-l1*h)*(1-LP)*(1-h*h/3)*h**3/3
assert positive_integral>3*c['Plo']*c['pa']

def result(z):
 S=F(0)
 steps=[F(-1),F(-1,4)]+[F(i,128) for i in range(-31,14) if F(i,128)<z]+[z]
 assert all(a<b for a,b in zip(steps,steps[1:]))
 for a,b in zip(steps,steps[1:]):
  bup=min(eneg(40*(1-b))[1],1)
  alo=eneg(40*(1-a))[0]
  S+=bare(b)[1]*(bup-alo)/40
 frac=Mabs*S/positive_integral
 un=Uw*S/positive_Dintegral
 return dict(z_upper=str(z),collected_shells=len(steps)-1,physical_Haar_lower_display=float(c['masslo'](-z)),
 cumulative_absolute_marker_ratio=str(F((frac.numerator*(1<<120)+frac.denominator-1)//frac.denominator,1<<120)),cumulative_absolute_marker_ratio_display=float(frac),
 cumulative_unmarked_mass_ratio_upper_display=float(un),positive_plus_whole_sector=frac<1)
Z=[F(0),F(1,20),F(1,16),F(1,14),F(1,13),F(1,12),F(1,10)]
out=dict(status='EXACT_SHARED_CHARACTER_INTEGRATION_BROAD_BOUND',uniform_four_link_Pf_ratio_display=float(pf),
 bare_heat_at_equator_display=list(map(float,bare(0))),uniform_kernel_character_tail_display=float(tail),
 matched_outside_eps=str(c['eps']),positive_geodesic_cap=str(h),positive_integral_strength_gain_display=float(positive_integral/(c['Plo']*c['pa'])),positive_pointwise_raw_at_edge_lower_display=float(Pbase-D2half*h*h),bare_quaternion_transverse_norm_bounds=[float(Qvec),float(Rvec)],sector_results=[result(z) for z in Z],cautions='does not pay remaining acute hemisphere')
print(json.dumps(out))
