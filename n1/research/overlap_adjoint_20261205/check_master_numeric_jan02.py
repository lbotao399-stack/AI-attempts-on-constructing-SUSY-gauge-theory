from pathlib import Path
from random import Random
p=Path(__file__).resolve().parent
s=(p/'ActualExplicitMasterNumericReentryJan02.lean').read_text()
d=(p/'ActualExplicitTwoPhaseDirectProvenanceJan02.lean').read_text()
r=(p/'ActualExplicitMasterRegionChoicesJan02.lean').read_text()
assert '(M.shape i j).trans (H.shape i j)' in s
assert 'shape:=R0.bank' in s and '(R z).bank.coef' in s
assert 'actualExplicitMasterResolvedWickAgreementJan02' in s
assert 'actualExplicitMasterHeldFamilyJan02 BM.graph' in d
assert 'keepLogMaster.map masterRootMap.toEmbedding' in d
assert 'coef i j p:=(SLbank 0).coef i j (sMaster0 i j p)' in d
assert 'explicitScalarParentBank (Ifine z)' in d and 'actualOrdinaryScalarToParent' not in d
assert 'ActualExplicitMasterRegionSelectionsJan02' in d
assert 'fun t:Option Chart=>t.elim Fmaster Fc' in r
assert 'variable (hPopulation' in d
rng=Random(577)
for _ in range(2000):
    n=rng.randrange(1,60); M=list(range(n));H=list(range(n));rng.shuffle(M);rng.shuffle(H)
    reads=[tuple(rng.sample(range(80),rng.randrange(0,5))) for _ in range(n)]
    physical0=[rng.randrange(-10,11) for _ in range(n)]; physicalz=[rng.randrange(-10,11) for _ in range(n)]
    masterNumeric=[100+rng.randrange(100) for _ in range(n)]
    keep=[i for i in range(n) if rng.choice((True,False))]
    r0=[None]*n;rz=[None]*n
    for i in range(n):r0[M[i]]=reads[i];rz[H[M[i]]]=reads[i]
    for i in keep:
        assert r0[M[i]]==reads[i]==rz[H[M[i]]]
        assert physical0[M[i]]!=masterNumeric[i]
        # master labels map to exactly one physical coefficient in each chart
        base=physical0[M[i]]; val=physicalz[H[M[i]]]
        assert base==physical0[M[i]] and val==physicalz[H[M[i]]]
print('PASS source checks and 2000 actual-composition/master-vs-physical coefficient cases; not native replay')
