from random import Random
from itertools import permutations
from pathlib import Path
p=Path(__file__).resolve().parent
src=(p/'ActualExplicitGlobalComparisonComponentFactorJan02.lean').read_text()
assert 'actualExplicitDressedRegionWordEvenJan02' in src
assert 'actualComparisonHalfCAR' in src and 'actualWickSeparateSuffix' in src
assert 'actualEvenComponentSwap' in src
d=(p/'ActualExplicitTwoPhaseDirectProvenanceJan02.lean').read_text()
assert 'Option (ActualExplicitWholeSiteAdmissionPacketJan02' in d
assert 'TensorLabel ×' in d and 'MasterWholeSiteReads' in d
assert 'ActualExplicitProvenanceChainFiberJan02.valid I cs' in d
rng=Random(853)
def sgn(w):return (-1)**sum(a>b for i,a in enumerate(w) for b in w[i+1:])
tests=0
for _ in range(5000):
    comps=rng.randrange(1,6)
    # Each original unmarked E/K block even, but interleaved component role positions.
    labels=[rng.randrange(comps) for _ in range(rng.randrange(1,11))]
    deg=[2*rng.randrange(0,3) for _ in labels]
    slots=list(range(sum(deg)));rng.shuffle(slots)
    Arole=[];start=0
    for n in deg:Arole.append(sorted(slots[start:start+n]));start+=n
    Aworld=[a for B in Arole for a in B]
    Ac=[sorted(a for j,B in enumerate(Arole) if labels[j]==c for a in B) for c in range(comps)]
    sA=sgn([a for c in Ac for a in c])
    localA=1
    for c in range(comps):localA*=sgn([a for j,B in enumerate(Arole) if labels[j]==c for a in B])
    assert sgn(Aworld)==sA*localA
    # Local comparison surviving C after raw even regions/within-component pair deletions.
    cs=[2*rng.randrange(0,5) for _ in range(comps)]
    cslots=list(range(sum(cs)));rng.shuffle(cslots);Cc=[];start=0
    for n in cs:Cc.append(sorted(cslots[start:start+n]));start+=n
    sC=sgn([a for c in Cc for a in c])
    # Actual old direct three-list R=[]; group original sorted [A,C] by components.
    N=len(Aworld)
    grouped=[i for c in range(comps) for i in (Ac[c]+[N+j for j in Cc[c]])]
    sW=sgn(grouped)
    assert sW==sA*sC
    assert sW*sA*sC==1
    tests+=1
# Explicit odd-sublist counterexample: each component has total 2, not separately even.
assert sgn([0,2,1,3])==-1
print('PASS',tests,'unmarked actual separately-even role/region shuffle sign cancellations, and odd-sublist counterexample; not native replay')
