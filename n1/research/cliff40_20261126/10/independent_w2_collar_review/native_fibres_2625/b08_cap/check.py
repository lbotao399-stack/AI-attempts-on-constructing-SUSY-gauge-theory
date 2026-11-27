from fractions import Fraction as F
import json
N=36; Vs=N**3; eta=F(1,12*N**4)
# x=π/36 is above 157/(50N); monotonic 1-cos bound in this interval.
x=F(157,50*N)
gap=x*x/2-x**4/24-eta
assert gap>F(1,300)
r=F(1,2**39); d=2*r 
h=F(601,Vs)*d*d
curv=128*h
target=F(25,10**9)**2/(2*7884864)
assert curv<target
a=300*d
zlo=(1-a)**6*(1-48*d) 
zhi=(1+a)**6/(1-48*d)
assert zlo>F(99999999,10**8) and zhi<F(100000001,10**8)
# actual original neutral AP Green spin projector coefficients bounded by 1.
for m in (-eta,F(),eta):
 b=1+m
 assert all(0 < b**k/(1+b**36) < 1 for k in range(36))
print(json.dumps(dict(gamma_display=float(gap), cap_quaternion_radius=str(r),lower_Haar_mass=str(r**3/6),
 finite_volume_port_difference_display=float(h),curvature_error_display=float(curv),
 relative_ball_Z_ratio=[float(zlo),float(zhi)], threshold_display=float(target),
 global_ambient_weight_certified=False),indent=2))
