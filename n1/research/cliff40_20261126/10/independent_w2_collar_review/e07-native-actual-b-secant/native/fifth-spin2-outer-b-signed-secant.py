"""Original moving-q second variation for a substantive full-q secant; no simulated endpoint."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json,sys
src=Path('fifth-spin2-outer-b-fullq-continuation.py')
assert sha256(src.read_bytes()).hexdigest()=='09acd73ed610c942f3e0475c1ec03638ef860c978a8221114a2dea2b30c1c037'
s=src.read_text();s=s[:s.index('radii=[]')].replace('r0=F(1,2**20)','r0=F(1,2**17)')
scope={}
exec(compile(s,str(src),'exec'),scope)
scope['iv'].dps=65
co=scope['co'];D=scope['D'];Q=scope['Q'];near=scope['near'];r0=scope['r0']
exact=scope['ends'];score=exact(scope['score'])[1];wr=exact(scope['wder'])[1]
pscope=scope['scope'];bern=pscope['bern'];pieces=pscope['pieces']
P2=max(max(abs(y) for y in a)for a in pieces(bern([k*(k-1)*co[k]for k in range(2,len(co))]),4))
f=scope['f'];iv=scope['iv'];mw=scope['mw'];sin=scope['sine'];cos=scope['cosine']
w_direct_b=exact(iv.sqrt(cos*cos*mw+sin*sin*(1-mw)/3))[1]
# H=Q P; direction of q score and of w remain relative to their own distinct laws.
H0=Q*near;H1=6*Q*near+Q*D*wr
H2=36*Q*near+12*Q*D*wr+Q*(P2*wr*wr+D*w_direct_b)
B=H2+2*score*H1+(score+2*score*score)*H0
eps=F(1,2**21);lat=[F(4,25)-eps,F(4,25)]
ts=[(1-u*u)/(1+u*u)for u in reversed(lat)] # sorted b0
p=Path('fifth-spin2-outer-qsb-density.py');st=p.read_text();dens={}
assert sha256(p.read_bytes()).hexdigest()=='5ded474b9588a880f704b123b9415f89b4a08ff2b4ac3e1e89bc09089a35e39a'
exec(compile(st[:st.index('bands=')],str(p),'exec'),dens)
mass=dens['prob'](*ts,1)
angle=2*eps
cut=scope['tail'];anchor_upper=scope['hi']+cut
radius=B*angle*angle/8
def polymax(a,b,r):
 # Maximization over linear interpolation coordinate and its true second-order remainder.
 D=4*r
 u=min(F(1),max(F(0),(b-a+D)/(2*D)))
 return (1-u)*a+u*b+D*u*(1-u)
deck=scope['j']
ep=lat[0];b=[ts[1],F(0),2*ep/(1+ep*ep),F(0)]
assert sum(x*x for x in b)==1
weak=F(-12,10**10)
test=polymax(anchor_upper,weak,radius)
assert test<0 and weak>-radius
out=dict(usable_endpoint_true_upper_display=float(weak),maximum_interval_upper_at_usable_endpoint_display=float(test),status='ACTUAL_Q_ANCHOR_AND_CERTIFIED_NONLOCAL_B_SECANT_GATE_NO_NEW_NODE_ASSUMED',
 anchor_fixed_b=deck['b'],target_endpoint_b=list(map(str,b)),target_u_exact=str(ep),
 true_b0_band_exact=list(map(str,ts)),true_b0_band_display=list(map(float,ts)),reference_b_mass=mass[0],reference_b_mass_display=mass[1],
 absolute_second_angular_derivative_upper_exact=str(B),absolute_second_angular_derivative_upper_display=float(B),
 angle_span_upper=str(angle),maximum_linear_interpolation_error_exact=str(radius),maximum_linear_interpolation_error_display=float(radius),
 anchor_true_upper_display=float(anchor_upper),sufficient_endpoint_true_upper_exact=str(-radius),sufficient_endpoint_true_upper_display=float(-radius),
 exact_endpoint_native_cells_needed=2935296,exact_endpoint_q_nodes=28,exact_endpoint_w_rows_per_q=112,
 complete_b_integration_not_claimed=True)
if len(sys.argv)>1:
 j=json.loads(Path(sys.argv[1]).read_text())
 assert j['status']=='ACTUAL_COMPLETE_Q_FIXED_B_NATIVE_E07_NO_B_INTEGRATION' and list(map(F,j['b']))==b and j['actual_all_q_nodes']==28
 hi=F(j['full_fixed_b_actual_true_kernel']['exact'][1])
 u=polymax(anchor_upper,hi,radius)
 out['verified_new_endpoint_upper_exact']=str(hi)
 out['outward_continuous_band_upper_exact']=str(u)
 out['outer_band_strict_negative']=u<0
 if u<0:out['outer_band_signed_weighted_upper_exact']=str(u*F(mass[0][0]))
print(json.dumps(out))
