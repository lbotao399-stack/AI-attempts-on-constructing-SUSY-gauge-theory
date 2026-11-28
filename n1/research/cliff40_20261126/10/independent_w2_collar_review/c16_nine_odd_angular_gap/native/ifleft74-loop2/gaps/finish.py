from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import json
P=Path('ifleft74-loop2/gaps'); B=Path('ifleft74-loop2/verified.json')
assert Q(json.loads(B.read_text())['mixed_tail'])<Q('.04469')
def ul(v):
 z=-((-v.numerator*10**12)//v.denominator);return ('-' if z<0 else '')+str(abs(z)//10**12)+'.'+f'{abs(z)%10**12:012}'
a={str(s):Q((P/f'gate{s}.log').read_text().split()[1]) for s in (0,1)}
center=max(a.values())+Q('.04469'); assert center<0
h=Q(1,5200);u=Q(-3,5);assert 1-(u-h)**2>Q(9,16)
d=Q(4,3)*h;L=d/(1-2*d);E=Q(236);A=Q(1);Ak=Q(5);U=Q(5);Uk=Q(257,8)
cost=Uk*L+U*E*(2*L+L*L)+U*d+2*A*L*(Ak+A*E)+2*A*(Ak*L+A*E*(2*L+L*L)+A*d)
J=center+cost;assert J<0
print(json.dumps(dict(scope='native left 9 odd double-cycle, 65 frozen; full independent p1 radial and positive width p2 radial with both source and relative p2 angles unrestricted; spectator radials factorize',p1=['-3/5','3/5'],p2=[str(u-h),str(u+h)],p2_radial_center=str(u),p2_all_directions=True,source_all_directions=True,gate_hemisphere_finite_upper={k:ul(v) for k,v in a.items()},all_angle_center_physical_upper=ul(center),radial_transport_allowance=ul(cost),joint_physical_upper=ul(J),partition_relative_fixed_same_axes_center_lower=str(1-Q(41,6)*h-d),both_radial_orders_145_151=True,dual_line_cross_checks='all 145 x four source x six jet perpendicular coefficients + all 13 x four source x six jet p1=.6 native widep2 independent coefficients, on both hemispheres',sha={str(p):sha256(p.read_bytes()).hexdigest() for p in [B,P/'run.cpp',P/'gate.cpp',P/'check.py',P/'a0-145.csv',P/'a0-151.csv',P/'gate0.log',P/'gate1.log']}),indent=2))
