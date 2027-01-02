from pathlib import Path
p=Path(__file__).parent
s=(p/'ActualFirstFlatSignedRouteReads432.lean').read_text()
assert 'def actualFirstSignedRouteStep432' not in s
assert 'import ActualFirstSignedPhysicalFaceAnchor432' in s
assert s.count('actualFirstSignedRouteStep432')>5
t=(p/'ActualFirstTopBasedChord432.lean').read_text()
assert 'actualFirstSignedSiteAdd432' in t and 'chordConj' in t
u=(p/'ActualFirstSignedPhysicalFaceAnchor432.lean').read_text()
assert 'actualFirstFineSiteCoreEqPaper432' in u and 'Paper.fineSite x:=rfl' in u
print('PASS: exact source alias binding and duplicate declaration removal')
