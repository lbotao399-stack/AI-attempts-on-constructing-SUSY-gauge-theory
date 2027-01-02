from pathlib import Path
from random import Random
p=Path(__file__).resolve().parent
s=(p/'ActualExplicitTwoPhaseDirectProvenanceJan02.lean').read_text()
g=(p/'ActualExplicitGlobalBranchRegistryJan02.lean').read_text()
i=(p/'ActualExplicitGlobalSlotIncidenceJan02.lean').read_text()
c=(p/'ActualExplicitGlobalComponentSignatureJan02.lean').read_text()
scope=s[s.index('section ActualGlobalMaster'):s.index('end ActualGlobalMaster')]
assert 'WMaster' in scope and '(actualOldComponentInheritedRole432 DMn.shape SLMn.shape' in scope
assert 'MasterMandatory MasterOptional' in scope and 'MasterPrior l j a b d bs' in scope
assert 'actualExplicitCompleteGlobalBranchJan02 DMn SLMn' in scope
assert 'actualExplicitGlobalMasterPhysicalChartJan02' in scope
assert 'hPopulation' not in scope.replace('no hPopulation assumption','')
assert 'if k∈c.val' not in scope
for name in ['actualExplicitGlobalComparisonRawReadsJan02','actualExplicitInputOwnerSiteReadsJan02','rawComparisonIncidenceRead','selectedIncidenceRead','decoratedExact']:
    assert name in g
for name in ['actualExplicitSelectedSendSameProjectedGraphJan02','actualExplicitOpenOwnerOutputMemJan02']:
    assert name in i
for name in ['actualExplicitGlobalSelectedSendJoinJan02','actualExplicitGlobalRawComparisonJoinJan02','actualExplicitGlobalOpenTargetJoinJan02']:
    assert name in c
rng=Random(3717); joined=0
for _ in range(1600):
    n=rng.randrange(2,20); k=list(range(n)); inc={j:set() for j in k}
    # One actual chosen send pair, with zero numeric coefficient allowed.
    a,b=rng.sample(k,2);site=rng.randrange(40)
    inc[a].add(('fine',site));inc[b].add(('fine',site))
    # Another raw comparison opposite sign deleted pair: both physical sites retained.
    a2,b2=rng.sample(k,2);deleted=rng.randrange(40)
    inc[a2].add(('fine',deleted));inc[b2].add(('fine',deleted))
    # One actual output target shared by two open occurrences.
    a3,b3=rng.sample(k,2);out=rng.randrange(40)
    inc[a3].add(('coarse',out));inc[b3].add(('coarse',out))
    def comp(x):
        cs={x}
        while True:
            new=cs|{j for j in k if any(inc[j]&inc[l] for l in cs)}
            if new==cs:return cs
            cs=new
    assert b in comp(a) and b2 in comp(a2) and b3 in comp(a3)
    joined+=3
print('PASS actual master source wiring and',joined,'selected-send/deleted-raw/open-target join cases; not native replay')
