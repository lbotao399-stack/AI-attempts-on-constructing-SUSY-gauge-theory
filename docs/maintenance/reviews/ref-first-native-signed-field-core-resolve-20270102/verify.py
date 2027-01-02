from pathlib import Path
import re
p=Path(__file__).parent
core=(p/'ActualOldOrdinarySignedNativeFieldCore432.lean').read_text()
for name in ['actualOldOrdinarySignedNativeField432','actualOldOrdinarySignedStoredInv432','actualOldOrdinarySignedNativeStored432','actualOldOrdinaryPhysicalColumn432']:
 assert re.search(r'(?m)^def '+name+r'\b',core)
 for late in ['ActualOldAllChannelCopiedAffineRows432.lean','B7ActualOldOrdinarySharedReferenceTable432.lean']:
  assert not re.search(r'(?m)^def '+name+r'\b',(p/late).read_text())
for n in ['Step05ActualFirstRawTaggedAllChannelInput432','ActualOldSignedPhysicalOrientedAnchor432']:
 s=(p/(n+'.lean')).read_text()
 assert 'import ActualOldOrdinarySignedNativeFieldCore432' in s
 assert 'import ActualOldAllChannelCopiedAffineRows432' not in s and 'import B7ActualOldOrdinarySharedReferenceTable432' not in s
assert 'theorem advance_equal' in (p/'ActualKernelReindexCore432.lean').read_text()
assert 'theorem advance_equal' not in (p/'ActualKernelReindex.lean').read_text()
assert 'theorem actualOldNativeGroupSourceFace432' in (p/'ActualOldNativeGroupSourceFaceCore432.lean').read_text()
assert 'theorem actualOldNativeGroupSourceFace432' not in (p/'ActualOldSignedNativeGroupFaceRead432.lean').read_text()
print('PASS: exact declaration extraction, no duplicate and true first imports narrowed')
