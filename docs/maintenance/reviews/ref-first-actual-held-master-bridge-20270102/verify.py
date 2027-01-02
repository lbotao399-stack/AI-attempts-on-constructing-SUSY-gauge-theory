from pathlib import Path
s=(Path(__file__).parent/'ActualFirstRawDecorationAndOwnerTransport432.lean').read_text()
assert '{T with order:=ord, z:=frm}' in s
assert 'actualFirstHeldRawCanonicalMasterInput432' in s
assert 'A.rawNative z' in s and 'A.Ubar' in s and 'A.cut' in s
assert 'actualFirstPrAnchorsSameShape432' in s
for n in ['moveInner','moveFull','moveOwnerMembership','moveMask','moveSeedCount']:
 assert n in s
assert s.count(':=rfl')>=5
print('PASS: exact decoration/held field and dependent owner transport source wiring')
