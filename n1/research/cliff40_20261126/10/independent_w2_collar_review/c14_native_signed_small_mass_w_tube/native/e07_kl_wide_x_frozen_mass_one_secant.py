from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
def f(z):
 s,m,e,_=z;return (-1)**s*F(m)*F(2)**e
a=Path('e07_kl_wide_x_directed_cofactor.json')
b=Path('e07_kl_wide_x_directed_cofactor_mp.json')
c=Path('e07_kl_wide_x_actual_chart_gate.json')
d=Path('e07_kl_wide_x_frozen_w_rotating_gate.json')
A,B,C,D=[json.loads(p.read_text())for p in (a,b,c,d)]
assert 'm=1e-9' in B['scope'] and len(B['nodes'])==72
l,u=map(f,A['even']); L,U=map(f,B['even'])
M=F(C['Rsecond_bound']); assert M<F('1.1')
h=F('1e-9')
# In either direction, |f'(0)|≤|secant|+Mh/2; apply Taylor plus Mh²/2.
slope=max(abs(L-u),abs(U-l))/h+M*h/2
top=u+slope*h+M*h*h/2
assert top<F('-6.7e-18')
wpad=F('1.30318e-18')+F('9.94945e-19')
assert top+wpad<F('-4.40e-18')
out=dict(scope='frozen p/r/exterior axial w or rotating w tube, true full x with original signed common Pfree, |m|<=1e-9',
 endpoints=[[float(l),float(u)],[float(L),float(U)]],mass_derivative_bound=float(slope),mass_frozen_margin=float(-top),mass_w_tube_margin=float(-top-wpad),
 inputs={p.name:sha256(p.read_bytes()).hexdigest()for p in (a,b,c,d)})
Path('e07_kl_wide_x_frozen_mass_one_secant.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
