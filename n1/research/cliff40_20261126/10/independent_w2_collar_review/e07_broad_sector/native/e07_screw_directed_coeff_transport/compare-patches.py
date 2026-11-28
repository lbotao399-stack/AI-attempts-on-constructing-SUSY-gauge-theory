import json,contextlib,io,runpy,sys
from hashlib import sha256
from fractions import Fraction as F
from pathlib import Path
from math import factorial
from check import I
def get(name,hash,argv):
 p=Path(name);assert sha256(p.read_bytes()).hexdigest()==hash
 sys.argv=[str(p)]+argv
 with contextlib.redirect_stdout(io.StringIO()):return runpy.run_path(str(p),run_name='__main__')
argv=sys.argv[1:]
A=get('middle-open.py','71b9e172eeb938cb79d68e6b30e8c8c76e0df9b752837f927f0226b5e0726d8c',argv)
G=A['c'];old=G['c'];k=G['K'];m=G['Mp'];emp=G['Mbase']
NL,NH,DL,DH=[old[z] for z in ('NL','NH','DL','DH')]
nlo,nhi=A['nlo'],A['nhi'];Q=1/(1-2*k);Klo,Khi=A['Klo'],A['Khi']
assert F(17,10)**6<25
N=15552
eps=F(1,2**50)
# Continuity of all physical outside links, exact one-law ratio (source not frozen).
def outer(B,Z,inv):
 q=8*inv*eps
 L=512*eps+64*7754*eps**2+(48*(inv+2)*8*eps+165888*eps**2+N*q*q/(2*(1-q)))/2
 s=720*eps
 delta=(s*inv/(1-q)*(7+s)+7*inv*inv*8*eps/(1-q)*(7+s)+7*inv*s)/216
 return L,Z*(B*L+delta)/(1-L)
# Positive pole: enlarged port-based angle cap from MIDDLE, same smaller outside for both patches.
hp=F(1,2**15)
Ip=1/(1-2*hp*k)
p1=8+40*hp+12*Ip*k
p2=48+6*(4*Ip*k+(2*Ip*k)**2)
m0=emp+2*hp*Ip*m;m1=2*Ip**2*m;m2=(4*Ip**2+16*k*Ip**3)*m
Dp=DH/(1-p1*hp)
Epa=Dp*((p1*p1+p2)*m0+2*p1*m1+m2)*hp**2/2
Lp,Epe=outer(m0,Dp,10)
Plo,Phi=NL-Epa-Epe,NH+Epa+Epe
Wp_lo,Wp_hi=DL*(1-p1*hp)*(1-Lp),Dp/(1-Lp)
assert Plo>0
# At the negative equator the five unrelated w faces have a common prefactor.
# Remove this known positive pure angle contribution during sign transport, put it back for patch mass.
nM0=emp+2*Q*m;nM1=2*Q**2*m
n1=8+12*Q*k
Bmin=(1-4*sum(old['lweights']))*(1-2*k)**6*Klo
assert Bmin>0
def negative(h):
 Z=25*Khi/(1-n1*h)
 L,Eext=outer(nM0,Z,57)
 Eang=Z*(n1*nM0+nM1)*h
 qmin,qmax= -nhi-Eang-Eext,-nlo+Eang+Eext
 assert qmin>0
 gainlo,gainhi=1-40*h,1/(1-40*h)
 dwlo=Bmin*(1-n1*h)*(1-L)
 dwhi=Z/(1-L)
 return qmin*gainlo,qmax*gainhi,dwlo*gainlo,dwhi*gainhi,qmin/dwhi,Eang,Eext
r0=negative(F(1,2**39))
r1=negative(F(1,2**36))
# Exact Wilson scalar e^-40, separated from raw marked bits, and exact angular Haar ratio bounds.
t=F(40); v=sum(t**n/factorial(n) for n in range(180))
explo,exphi=1/(v+t**180/factorial(180)/(1-t/181)),1/v
def ha(h):
 r=6*h/hp**3
 return r*(1-h*h),r/(1-hp*hp/3)
def ratio(h,neg):
 a,b=ha(h)
 nqlo,nqhi,dqlo,dqhi,nmark,_,_=neg
 lo=explo*a*nqlo/Phi;hi=exphi*b*nqhi/Plo
 dl=explo*a*dqlo/Wp_hi;dh=exphi*b*dqhi/Wp_lo
 return dict(angle_half_width=str(h),marked_ratio_exact=[str(lo),str(hi)],marked_ratio_display=[float(lo),float(hi)],
 raw_fibre_negative_magnitude_display=[float(nqlo),float(nqhi)],unmarked_mass_ratio_display=[float(dl),float(dh)],
 unmarked_mass_ratio_exact=[str(dl),str(dh)],negative_marker_strict_upper_display=-float(nmark),
 exact_positive_total_of_two=hi<1)
out=dict(status='SAME_NATIVE_Z_COMPARISON_ONLY_ON_TWO_PATCHES',
 positive_angle_half_width=str(hp),common_5180_outer_raw_su2_chord=str(eps),positive_raw_display=[float(Plo),float(Phi)],
 positive_denominator_display=[float(Wp_lo),float(Wp_hi)],exact_relative_wilson_prefactor='exp(-40)',
 original_narrow_band=ratio(F(1,2**39),r0),extended_negative_band=ratio(F(1,2**36),r1))
print(json.dumps(out))
