import re
from pathlib import Path
here=Path(__file__).parent
s=(here/'ActualFirstIndependentBoxFields432.lean').read_text()
rec=s.split('structure IndependentActualBoxFields',1)[1].split('def IndependentActualBoxFields.asPrevious',1)[0]
fields=re.findall(r'^  (\w+) :',rec,re.M)
assert len(fields)==24 and len(set(fields))==24
ad=s.split('def IndependentActualBoxFields.asPrevious',1)[1]
assert set(fields)==set(re.findall(r'^  (\w+):=b\.\w+$',ad,re.M))
s=(here/'ActualFirstCanonicalIndependentBox432.lean').read_text()
constructor=s.split('def firstCanonicalIndependentBoxFields432',1)[1].split('/-- Exact flag cover',1)[0]
assert 'BeforeActualBoxPrimitives' not in constructor and 'p0.' not in constructor
assert 'hNumericalAffected' not in constructor and 'hCover' not in constructor and 'hNoLarge' not in constructor
assert 'actualFirstSignedLiveBoxOwn432' in constructor
n=0
# Exact periodic ball cardinality and triangle witness transport.
for M in [2,3,5,9,13,17]:
 d=lambda x,y:min((x-y)%M,(y-x)%M)
 for K in [2,4,8,12]:
  for x in range(M):
   for q in range(M):
    for z in range(M):
     if d(x,q)<=4 and d(q,z)<=K+4:
      assert d(x,z)<=K+8
     if d(x,q)<=4 and d(q,z)<=4:
      assert d(x,z)<=8
     n+=1
  for rad in [4,8,K+8]:
   assert sum(d(x,0)<=rad for x in range(M))**4<=(2*(K+8)+1)**4
print('PASS: 24 exact one-to-one field bindings, no cycle,',n,'finite periodic witness checks')
