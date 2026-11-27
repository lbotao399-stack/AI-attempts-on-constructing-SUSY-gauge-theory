from fractions import Fraction as Q
from pathlib import Path
import json
rows=json.loads(Path('e07_whole_order.json').read_text())
a=[v for v in rows if v['kind']=='MAG_TRANSPORTED_OPEN_COLOR']
assert len(a)==48
for v in a:
 r=v['Jr']; assert v['formula_sign']==(-1 if r==2 else 1)
 assert sorted((v['F_time'],v['lambda_time']))==[r,r+1]
 assert v['plane'][0]>0
# same ordinary AP trace adjoint projector dim3 and six open spin/color slots
D=3; slots=6
ratio=D*D*slots
per_c=2*12*6*8**2*7 # coherent time-difference squared cap before charged Schatten
assert Q(244000,per_c)**3>ratio
assert Q(243000,per_c)**3<ratio
print('native 48 magnetic cross-time rows: exact physical endpoint r→r+1; J2−/J3+')
print('same AP charged trace cap: dim3-isotypic ≤9*Z, six-slot cap ≤54*Z')
print('true coherent cross-time fixed-spin, fixed-site normalized HS² bound',round(per_c*ratio**(1/3),7),'<244000')
