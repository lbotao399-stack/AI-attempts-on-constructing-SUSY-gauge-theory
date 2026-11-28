"""Strict signed stereographic b-band interpolation with genuine endpoint native tapes."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
p=Path('fifth-spin2-conditional-w-native-patch.py')
txt=p.read_text()
exec(compile(txt[:txt.index("w=load('fifth-spin2-conditional")],str(p),'exec'),globals())
c1=mx
c0=max(max(abs(v)for v in r)for r in pieces(bern(c),4))
c2=max(max(abs(v)for v in r)for r in pieces(bern([i*(i-1)*c[i]for i in range(2,len(c))]),4))
Q0=5*A
# Q(q,s(theta),w) is a true trig polynomial of degree <=6. Bernstein yields sup derivatives <=6^j ||Q||.
# t=(cos(theta),sin(theta))·w has |t'|,|t''| <=1, and the reference w tilt is fixed.
B=36*Q0*c0+12*Q0*c1+Q0*(c2+c1)
u=F(4,25);eps=F(1,2**23)
pts=[(1-(u+e)**2)/(1+(u+e)**2)for e in (eps,-eps)]
# theta=2atan(u), so endpoint angular spread <=4 eps.
err=B*(4*eps)**2/8
prefix=Path('fifth-spin2-outer-qsb-density.py')
t=prefix.read_text()
exec(compile(t[:t.index('bands=')],str(prefix),'exec'),globals())
mass=list(map(F,prob(*pts,1)[0]))
def L(path):
 j=json.loads(Path(path).read_text())
 assert j['actual_geometries']==104832 and j['independent_direct60_comparisons']==36
 return j
endpoints=[L('fifth-spin2-high95-'+side+'-final.json')for side in ('loU','hiU')]
y=[list(map(F,j['complete_degree60']['exact']))for j in endpoints]
line_hi=max(r[1]for r in y)+err+tail
assert line_hi<0
# Lift the band to full-rank q volume: s=b^-1 q has identical chord to q, while U0 remains fixed.
J=F(5148,10000)
for k in range(30,65):
 dq=F(1,2**k)
 tube_hi=line_hi+(5*J+20*A)*c0*dq
 if tube_hi<line_hi/2:break
else:raise ValueError
assert (F(24)+40*pts[0])*F(4,5)-64*dq>49
assert F(11,4)**15<4000000
# e^{(24e0+40b)·q}/Z(norm) > exp(-15); q Haar chord cap >= dq^3/20.
outer_mass=mass[0]*dq**3/80000000
def enc(x):return dict(exact=list(map(str,x)),display=list(map(float,x)))
data=dict(status='NATIVE_HIGH95_ACTUAL_ENDPOINT_INTERVAL_AND_TRUE_QS_REFERENCE_VOLUME',
 exact_b0_band=enc(pts),endpoint_complete_cut_intervals=list(map(enc,y)),native_second_derivative_bound_display=float(B),
 sign_interpolation_error_display=float(err),analytic_kernel_tail_display=float(tail),fixed_q_true_conditional_upper_display=float(line_hi),
 independent_q_lift_chord_exact=str(dq),robust_true_conditional_upper_display=float(tube_hi),
 target_b_reference_mass=enc(mass),true_joint_reference_mass_lower_exact=str(outer_mass),true_joint_reference_mass_lower_display=float(outer_mass),
 full_global_sign_unknown=True)
print(json.dumps(data))
