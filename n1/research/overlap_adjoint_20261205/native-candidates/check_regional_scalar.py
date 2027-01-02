"""Exact finite moved-out comparison scalar coefficient and source structure."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import factorial
from pathlib import Path
P=Path(__file__).parent
s=(P/'ActualCorrectedRegionalClosedScalarJan02.lean').read_text()
assert 'Path x y:=Σj:Fin q,(RP j).Path x y' in s
assert '(I j.val).coef x y p-(I (j.val+1)).coef x y p' in s
assert 'actualOldCumulativeHybridScalarReads432 s cutF Fσ Vstar regionOf j.val' in s
assert 'actualOldCumulativeHybridScalarReads432 s cutF Fσ Vstar regionOf (j.val+1)' in s
assert 'actualOrdinaryScalarToParent' in s and 'regionalClosedScalarTraceTelescope' in s
d=(P/'ActualOriginalCorrectedDirectProvenanceJan02.lean').read_text()
assert 'SLbank" z=>addPath (SLbase z) (SLregion z)' in d
assert 'SLregion" z=>actualRegionalClosedScalarBank' in d
assert d.index('SLregion"')<d.index('regionReads"')<d.index('read0"')<d.index('variable (c:ActualPhysicalComponent')
assert 'actualOldRHSDecorateOwnerRead432 RF RC C.forest C.gaugeStep.L (regionReads k)' in d
assert 'regionWin k' in d and 'actualOldNativeCoarseHeldReads432 M C.cutC SL (SLreads 0)' in d
assert '| .inl (.inl (.inr q))=>actualOldOutputSclRawPhysicalRead432' in d
assert 'actualOldNativeCoarseSelectedFirstDivisor432' in d and 'actualOldNativeCoarseSelectedPostValue432' in d
assert 'actualFixedSymmetricSelectedRegionWords m Fc Vsc' in d
# Every finite scalar root occurrence uses its region ordinal, even if previous
# own rooted paths alias to the same coarse parent. Compare original ordered
# scalar words with moved-out multiset closed key factor for each degree.
cases=0
for n in range(1,6):
 for deg in range(7):
  vals=[Q((i+2)*(-1)**i,i+5) for i in range(n)]
  by={}
  for word in product(range(n),repeat=deg):
   m=tuple(word.count(i) for i in range(n))
   c=Q(1,factorial(deg))
   for i in word:c*=vals[i]
   by[m]=by.get(m,Q(0))+c
  for m,c in by.items():
   exp=Q(1)
   for i,k in enumerate(m):exp*=vals[i]**k/Q(factorial(k))
   assert c==exp
   # multiply by same graph/rotation exterior coefficients; scalars commute
   raw=(Q(2,7),Q(-3,11),Q(0),Q(5,13))
   assert tuple(x*c for x in raw)==tuple(exp*x for x in raw)
   cases+=1
# Exact telescope after root-to-parent route; roots sharing parent retained.
for q in range(7):
 for r in range(1,8):
  I=[[Q((j+1)*(k+3)*(-1)**(j+k),j+k+5) for k in range(r)] for j in range(q+1)]
  pr=[k%3 for k in range(r)]
  for parent in range(3):
   delta=sum(I[j][k]-I[j+1][k] for j in range(q) for k in range(r) if pr[k]==parent)
   old=sum(I[0][k] for k in range(r) if pr[k]==parent)
   end=sum(I[-1][k] for k in range(r) if pr[k]==parent)
   assert delta==old-end and -old+delta==-end
   cases+=1
print('PASS: exact original-region ordered factorial vs closed-key multiset, parent telescope, source order:',cases)
