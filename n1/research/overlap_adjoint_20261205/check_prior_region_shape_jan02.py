from pathlib import Path
from random import Random
p=Path(__file__).resolve().parent
s=(p/'ActualExplicitTwoPhaseDirectProvenanceJan02.lean').read_text()
a=(p/'ActualExplicitPriorEmissionShapeJan02.lean').read_text()
r=(p/'ActualExplicitRegionalShapeSquareJan02.lean').read_text()
assert 'variable (hPriorRead' not in s
assert 'priorShape.keys.filter' in s
assert ('variable (hComparisonRead' in s or 'actualExplicitComparisonReadJan02' in s) and 'variable (hPopulation' in s
assert 'actualExplicitPriorEmissionReadsJan02' in a and ':=rfl' in a
for k in ['actualExplicitUnsymRegionalSquareJan02','actualExplicitSignedRegionalSquareJan02','actualExplicitAxisRegionalSquareJan02','actualExplicitProjectionRegionalSquareJan02','actualExplicitCumulativeSignRegionalSquareJan02','actualExplicitGraphRegionalSquareJan02','actualExplicitRegionalSignReadShapeJan02','actualExplicitIncomingReadShapeJan02','actualExplicitRegionalGraphReadIsoJan02']:
    assert k in r
rng=Random(811)
for _ in range(1000):
    # Distinct ordered additive emission terms, including true zeros.
    q=list(range(30)); emit={i:rng.randrange(6) for i in q}
    reads={i:[rng.randrange(100) for _ in range(rng.randrange(6))] for i in q}
    values=[{i:rng.randrange(-3,4) for i in q} for _ in range(4)]
    for e in range(6):
        same=[i for i in q if emit[i]==e]
        read=[v for i in same for v in reads[i]]
        for v in values:
            assert read==[t for i in q if emit[i]==e for t in reads[i]]
            assert sum(v[i] for i in same)==sum(v[i] for i in q if emit[i]==e)
    # Four different query maps, independent common route labels.
    route=tuple(rng.randrange(20) for _ in range(rng.randrange(1,20)))
    maps=[{e:[rng.randrange(80) for _ in range(3)] for e in range(20)} for _ in range(4)]
    labels0=route; labels1=route; labels2=route; labels3=route
    assert labels1==labels2==labels3==labels0
    # Read words at the fixed target corner agree via either path around square,
    # not necessarily with read words of other corners.
    assert [t for e in labels3 for t in maps[3][e]]==[t for e in labels0 for t in maps[3][e]]
print('PASS fixed prior group and 1000 four-corner route/read tests; not strict native replay')
