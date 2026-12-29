"""Independent ordinary cross-root m2(S,B) scalar obtained from both SY fan/chain with S(y) spectator."""
from pathlib import Path
from hashlib import sha256
import runpy
root=Path(__file__).parent
f=root/'check_twist_comparison_N8_closed_SY_ordinary_double_mixed_fan_full_Cartan_dec29.py'
b=root/'check_twist_comparison_N8_closed_SY_ordinary_connected_GammaB_Cartan_dec29.py'
q=root/'check_twist_comparison_BS_scalar_rank_and_corrected_cocycle_dec29.py'
assert sha256(f.read_bytes()).hexdigest()=='22183e37695b6f0ff8ace43c66bf91148aecf216aefbb06a2e502ca34eaa5da1'
assert sha256(b.read_bytes()).hexdigest()=='f74f551bb7b95178cbae63f6dea97d695016951099f3de0b52485bf48f9db019'
assert sha256(q.read_bytes()).hexdigest()=='d799cd86b42b5d1e0b7e306523af91402a9802e8a21200579e150721e57e695d'
fn=runpy.run_path(str(f));bn=runpy.run_path(str(b))
ns=runpy.run_path(str(q));globals().update(ns)
R0=add(dot((3,0),(0,3)),sc(dot((2,1),(1,2)),-3))
basis=invbasis(0,2,6)
assert len(basis)==1 and rank(basis+[R0])==1 and not not delta(R0)
def cartan(v):return {k:c for k,c in v.items()if all(z[2]==0 for z in k[0]+k[1])}
sr=cartan(mul(S,R0))
A=((),((0,1,0),(1,0,0),(1,2,0),(2,1,0)))
Bkey=((),((0,1,0),(0,3,0),(1,0,0),(3,0,0)))
assert sr=={A:F(-3),Bkey:F(-1)}
# All ordinary numeric factors derived BEFORE primary coefficient comparison.
fan_mixed=fn['acc']*fn['raw']/(fn['direct']-fn['cross'])*fn['conv']*1024
fan_extreme=fn['normalized']*1024
gamma_mixed=bn['factor']*bn['B']*1024
gamma_extreme=bn['factor']*bn['A']*1024
assert {A:fan_mixed,Bkey:fan_extreme}==sc(sr,F(-1,27))
assert {A:gamma_mixed,Bkey:gamma_extreme}==sc(sr,F(-1,18))
print('PASS ordinary cross-root pure-c N6 scalar uniqueness and both axes imply m2(S,B)=-5/54 t² R')
print('No claim actual measured product or proper/source corrections.')
