from pathlib import Path
from hashlib import sha256
src=Path('broad-character.py')
assert sha256(src.read_bytes()).hexdigest()=='7ff870732ec6b7df53eb3f12b84fd818d443443f83bb1759596a7e4ed64a150f'
txt=src.read_text(); b=txt.index('# Integrate the proved positive-pole Taylor lower')
exec(compile(txt[:b],str(src),'exec'),globals())
CC=c['c']; k=CC['k']; m=CC['m']; emp=CC['emp']
baseheat=bare(F(1))[1]
assert F(1591)<baseheat<F(1592)
# At old positive pole Pf_first3<=1 and r is independent in the bare heat.
# Every temporal derivative preserves literal q/r homogeneous source factors.
# So multiply by directed bare E|qvec| E|rvec| rather than fitting N(theta).
def candidate(h):
 inv=1/(1-2*h*k)
 l1=8+40*h+12*inv*k
 l2=48+6*(4*inv*k+(2*inv*k)**2)
 M0=emp+2*h*inv*m;M1=2*inv**2*m;M2=(4*inv**2+16*k*inv**3)*m
 sec=(baseheat*Qvec*Rvec/(1-l1*h))*((l1*l1+l2)*M0+2*l1*M1+M2)/2
 DH=CC['DH']/(1-l1*h)
 R,outer=CC['outer'](M0,DH,10)
 lower=CC['NL']-outer
 edge=lower-sec*h*h
 if edge<=0:return None
 p=(1-h*h/3)*(lower*h**3/3-sec*h**5/5)
 dp=CC['DL']*(1-l1*h)*(1-R)*(1-h*h/3)*h**3/3
 return (p,dp,h,edge,sec)
T=[candidate(F(j,65536)) for j in range(1,17)]
p,dp,h,edge,sec=max(t for t in T if t is not None)
assert h>F(1,16384)
def safe160(x):
 B=1<<160
 return F((x.numerator*B+x.denominator-1)//x.denominator,B)
def result(z):
 steps=[F(-1),F(-1,4)]+[F(i,128) for i in range(-31,24) if F(i,128)<z]+[z]
 total=F(0)
 for a,b in zip(steps,steps[1:]):
  total+=bare(b)[1]*(eneg(40*(1-b))[1]-eneg(40*(1-a))[0])/40
 S=Mabs*total/p
 return dict(zmax=str(z),raw_w_Haar_lower_display=float(c['masslo'](-z)),strict_absolute_ratio_upper=str(safe160(S)),
   strict_absolute_ratio_display=float(S),unmarked_mass_ratio_upper_display=float(Uw*total/dp),certified=True if S<1 else False)
out=dict(status='SHARPER_SAME_NATIVE_ANGULAR_TRUNCATION_NO_MARKED_FULL_SIGN',positive_geodesic_radius=str(h),
 positive_strict_raw_edge_display=float(edge),positive_quadratic_coefficient_upper_display=float(sec),
 positive_lower_integrated_vs_previous_simple_display=float(p/(c['Plo']*c['pa'])),
 sector_results=[result(z) for z in [F(0),F(1,12),F(1,10),F(1,8),F(2,15),F(1,7),F(3,20),F(1,6)]])
print(json.dumps(out))
