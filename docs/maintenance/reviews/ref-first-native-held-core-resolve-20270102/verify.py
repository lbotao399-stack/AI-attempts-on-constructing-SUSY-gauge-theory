from pathlib import Path
p=Path(__file__).parent
pairs=[
 ('ActualKernelReindexCore432.lean','ActualKernelReindex.lean',['coordinateEquiv','siteEquiv','sourceLink','sourceConfig']),
 ('ActualOwnerSourceGroupCore432.lean','ActualOwnerOriginalHeldHaar432.lean',['ownerLink','ownerSourceMulEquiv']),
 ('ActualNativeFieldPaperReindex432.lean','ActualOccupiedHeldPhysicalRepairPair432.lean',['actualNativeFieldToPaper','actualNativeFieldToPaper_reindex']),
 ('ActualFirstHeldPhysicalCoordinatesCore432.lean','ActualFirstSelectedHeldWickSource432.lean',['ActualFirstHeldPhysicalCoordinates','Q','rawNative','rawFine','rawMID','Q_source']),
]
import re
for core,late,names in pairs:
 c=(p/core).read_text();l=(p/late).read_text()
 for n in names:
  pat=rf'(?m)^(?:def|theorem|structure) {n}\b'
  assert re.search(pat,c),(core,n)
  assert not re.search(pat,l),(late,n)
 assert ('import '+Path(core).stem) in l
assert 'ActualOccupiedPhysicalWickPrimitiveBank432' not in (p/'ActualFirstHeldPhysicalCoordinatesCore432.lean').read_text()
print('PASS: exact extraction of 14 core declarations, 4 duplicate-free downstream replacements')
