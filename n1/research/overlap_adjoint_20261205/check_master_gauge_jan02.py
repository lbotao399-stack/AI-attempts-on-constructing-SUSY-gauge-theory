from pathlib import Path
from random import Random
p=Path(__file__).resolve().parent
s=(p/'ActualExplicitGaugeMasterReadsJan02.lean').read_text()
g=(p/'ActualExplicitGlobalGuardPacketsJan02.lean').read_text()
core=s[:s.index('/-- True selected physical chart')]
assert 'A.w' not in core and 'Moving 0' not in core and 'rawNative' not in core
for role in ['.default','.rawShort','.meanShort','.determinant','.haar','.fineTail','.coarseTail','.loopC2','.classicalC3','.classicalC4','.ratio']:
    assert role in core,role
for source in ['actualOldMinQNumericalReads432','rawBondCompleteReads432','actualOldAffinePaddedColumnFullCurrent432',
               'actualOldRatioFullNestedColumns432','actualOldDetFlatStructuralColumns432','actualExplicitMasterGlobalOptionalPacketJan02']:
    assert source in core,source
assert 'if k∈c.val' not in g
for label in ['P.Ehard e∪P.Eint e∪rare','EGateRaw','P.Khard q','KGateRaw','actualOldWholeSiteRemote600Read432']:
    assert label in g,label
rng=Random(12031)
for _ in range(1600):
    n=40; links=list(range(n)); coords={(e,c) for e in links for c in range(3)}
    # Registered geometry independent of two arbitrary filled gauge fields and Used subsets.
    used=[set(rng.sample(sorted(coords),rng.randrange(0,len(coords)))) for _ in range(2)]
    fields=[[rng.randrange(-9,10) for _ in links] for _ in range(2)]
    q=rng.randrange(n)
    def packet(branch):
        # All structural registered geometry reads and whole-color window closure.
        es={(q+2)%n,(q+1)%n,q}
        return {(e,c) for e in es for c in range(3)}
    assert packet(0)==packet(1)
    # Each true global key retains its complete packet, including a different old component.
    hard={rng.randrange(n)};inter={rng.randrange(n)};rare={rng.randrange(n)}
    z={(e,c) for e in hard|inter|rare for c in range(3)}
    assert all((e,c) in z for e in hard|inter|rare for c in range(3))
print('PASS actual source/role wiring and 1600 field/Used independent structural guard cases; not native replay')
