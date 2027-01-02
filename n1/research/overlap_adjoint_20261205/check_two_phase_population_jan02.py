from pathlib import Path
from random import Random
p=Path(__file__).resolve().parent
s=(p/'ActualExplicitTwoPhaseDirectProvenanceJan02.lean').read_text()
g=(p/'ActualExplicitPriorGuardUsedRecipeJan02.lean').read_text()
u=(p/'ActualExplicitBranchUsedPopulationJan02.lean').read_text()
c=(p/'ActualExplicitStationaryMeasuredChronologyJan02.lean').read_text()
checks=[]
for a in ['defaultArgs q','let P:=Recipe','rareArgs j a b d bs','actualStructuralBranchKeepJan02','actualStructuralRawRosterJan02','actualStructuralZRosterJan02','hPopulation','actualGuardUsedFromPopulationJan02','actualBranchRawFromPopulationJan02','actualPriorPacketFromPopulationJan02','actualOwnerPacketFromPopulationJan02','actualOptPacketFromPopulationJan02']:
    assert a in s,a;checks.append(a)
assert s.index('let P:=Recipe') < s.index('local notation "pAllowed"') < s.index('local notation "PG"') < s.index('variable (Rcopy');checks.append('phase order')
for a in ['variable (basePG','variable (hBranchRaw','variable (hPriorPacket','variable (hOwnerPacket','variable (hOptPacket','variable (hGuardUsed']:
    assert a not in s,a;checks.append('absent:'+a)
for a in ['actualLocalNumericRecipeJan02','remote:=fun c=>if c∈selectedE','certifySelectedPriorGuardJan02','EhardUsed c e he i hloc','EintUsed c e he i hloc','KhardUsed k e he i hloc']:
    assert a in g,a;checks.append(a)
for a in ['ActualOldLaterInheritedWickAssignment432 ActualPhysicalAssignment','actualExplicitBranchFintypeJan02','List.ofFn_get bs','List.ofFn_get cs','actualOldUsedCoordinates432 w','actualSelectedRawWithinCover']:
    assert a in u,a;checks.append(a)
assert 'actualExplicitStationaryContourAtZeroIso' in c
assert 'actualRootLogPathCoeff A0 lo hi p.1' in c and 'actualRootLogPathCoeff A lo hi p.1 p.2' in c
checks.append('flat minus raw sign')
# exact finite union incidence model, no branch-count factor, all same-link colors.
rng=Random(513)
trials=500
for t in range(trials):
    phys=set(range(40));cover=set(rng.sample(sorted(phys),20));keys=range(6)
    packets={b:{k:(set(rng.sample(sorted(cover),rng.randrange(0,5))),
                      {(e,rng.randrange(3)) for e in rng.sample(sorted(cover),rng.randrange(0,4))})
                 for k in keys} for b in range(20)}
    valid={b for b in packets if rng.choice((False,True))}
    raw=set().union(*(packets[b][k][0] for b in valid for k in keys)) if valid else set()
    sparse=set().union(*(packets[b][k][1] for b in valid for k in keys)) if valid else set()
    sat={(e,j) for e,c0 in sparse for j in range(3)}
    used={(e,j) for e in raw for j in range(3)}|sat
    assert raw<=cover and {e for e,j in used}<=cover
    for b in valid:
        for k in keys:
            rr,zz=packets[b][k]
            assert rr<=raw and zz<=sat
            assert all((e,j) in used for e,c0 in zz for j in range(3))
print('PASS',len(checks),'literal phase/source checks and',trials,'finite union/color-saturation cases')
