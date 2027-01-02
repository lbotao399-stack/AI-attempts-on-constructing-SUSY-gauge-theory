from pathlib import Path
s=(Path(__file__).parent/'ActualFirstCanonicalSelectorClosure432.lean').read_text()
for name in ['actualFirstRegisteredLocalOwnerLiveFinePr432','actualFirstRegisteredLocalOwnerFineClosure432','firstActualSignedRegisteredPathInput432','actualFirstRegisteredPrimitiveFaceInjective432','actualFirstRegisteredPrimitiveFaceDistance432']:
 assert name in s
assert '2*δ<1' in s and 'hSmallLocal' in s
from fractions import Fraction as F
n=0
for d in [F(1,10),F(1,4),F(49,100)]:
 for t in [F(1,100),F(1,2),F(3,10)]:
  for c in [F(i,100) for i in range(201)]:
   if c<=2*d*t: assert not t<c
   n+=1
print('PASS:',n,'strict threshold exact cases and source wiring')
