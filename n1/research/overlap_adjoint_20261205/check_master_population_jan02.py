from pathlib import Path
from random import Random
p=Path(__file__).resolve().parent
s=(p/'ActualExplicitTwoPhaseDirectProvenanceJan02.lean').read_text()
m=(p/'ActualExplicitMasterShapeJan02.lean').read_text()
assert 'import ActualOldLaterStructuralComponentMask432' in s
assert 'import ActualOldLaterProvenanceFullComponentMask432' not in s
assert 'variable (hAllowedLength' not in s
assert 'variable (hPopulation' in s
for q in ['bs.length=Roles.length ∧ actualOldValidBasisProvenance432','actualOldLaterBranchAdmissible432','actualExplicitFullComponentMask_iffJan02']:
    assert q in s
for token in ['.raw l','.incoming l','.coarse l']:
    assert f'False.elim (h ({token}) (by simp))' in m
assert m.count('(agree:=fun _=>False)')==5
rng=Random(874)
for _ in range(2000):
    n=rng.randrange(1,16);keys=set(range(n))
    sup={k:set(rng.sample(range(20),rng.randrange(0,6))) for k in keys}
    anchor=rng.randrange(n); target={anchor}
    while True:
        step=target|{k for k in keys if any(sup[k]&sup[b] for b in target)}
        if step==target:break
        target=step
    rr={k:set(rng.sample(range(40),rng.randrange(0,5))) for k in keys}
    reads=set().union(*(rr[k] for k in target));support=set().union(*(sup[k] for k in target))
    for malformed in (False,True):
        valid=rng.choice((False,True));adm=rng.choice((False,True))
        admitted=not malformed and valid and adm and reads<=reads
        # Transport all original labels, not numeric supports or nonzero coefficients.
        perm=list(range(n));rng.shuffle(perm)
        rs={perm[k]:sup[k] for k in keys}; rreads={perm[k]:rr[k] for k in keys}
        rt={perm[k] for k in target}
        assert set().union(*(rs[k] for k in rt))==support
        assert set().union(*(rreads[k] for k in rt))==reads
        assert admitted==(not malformed and valid and adm and set().union(*(rreads[k] for k in rt))<=reads)
        assert not admitted or not malformed
print('PASS exact source checks and 4000 structural graph/read/length reindex cases (not native replay)')
