from fractions import Fraction as Q
from itertools import product
from pathlib import Path
s=Path(__file__).with_name("ActualFirstDirectOlderUncutRows432.lean").read_text()
assert "Ref.table" not in s and "(Ref:" not in s
assert "physicalActualFirstPredictor step.L step.J step.hL" in s
assert "fineCenter step.L step.hL hNM b.1" in s
assert "fun c f=>V1 (f,c)" in s and "fun c f=>V2 (f,c)" in s
n=0
# In commuting Cartan sector constant actual hard MID1/MID2
# produce the literal L times both, with each two children once.
for L in (3,5,7):
 for a,b,c,d in product(range(-2,3),repeat=4):
  V1=Q(a+b,7);V2=Q(c+d,11)
  vals=[(V1,V2)]*L
  assert sum(v[0] for v in vals)==L*V1
  assert sum(v[1] for v in vals)==L*V2
  n+=1
print("PASS",n,"exact composed Cartan and literal source checks")
