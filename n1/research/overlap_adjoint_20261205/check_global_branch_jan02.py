from pathlib import Path
from random import Random
p=Path(__file__).resolve().parent
a=(p/'ActualExplicitGlobalBranchRegistryJan02.lean').read_text()
b=(p/'ActualExplicitGlobalComponentSignatureJan02.lean').read_text()
assert 'c:ActualPhysicalComponent' not in a and 'selected.keys' not in a
assert 'keys.filterMap (actualOldComponentInheritedRole432' in a
assert 'actualOldProvenanceRegisteredBranchFromReads432' in a
assert 'fun k=>rr k (keyRead k)' in a
for k in ['actualExplicitGlobalComponentAnchorJan02','actualExplicitEveryGlobalComponentClassJan02','actualExplicitComponentClassOldMaskJan02','actualExplicitComponentRawUnionJan02','actualExplicitComponentZUnionJan02']:
    assert k in b
rng=Random(3319)
count=0; expanded=0; strict_subsets=0
for _ in range(900):
    n=rng.randrange(2,15); keys=list(range(n))
    rng.shuffle(keys)
    init={k:{k} for k in keys}
    def comp(s,a):
        c={a}
        while True:
            c2=c|{k for k in keys if any(s[k]&s[j] for j in c)}
            if c2==c:return c
            c=c2
    groups={}
    for branch in range(8):
        # Full actual additional per-key old/optional assignment read support.
        support={k:init[k]|set(rng.sample(range(n),rng.randrange(0,3))) for k in keys}
        reads={k:[(k,0)]+[(k,j) for j in range(rng.randrange(0,3))] for k in keys}
        raw={k:{e for e in support[k]} for k in keys}
        z={k:{(e,rng.randrange(3)) for e in support[k]} for k in keys}
        seen=set()
        for anchor in keys:
            c=comp(support,anchor)
            first=next(k for k in keys if k in c)
            if len(c)>len(comp(init,anchor)):expanded+=1
            if anchor!=first:continue
            assert frozenset(c) not in seen;seen.add(frozenset(c))
            rr=tuple(x for k in keys if k in c for x in reads[k])
            sig=(first,frozenset(c),frozenset().union(*(support[k] for k in c)),frozenset(rr))
            groups.setdefault(sig,[]).append((branch,{x for k in c for x in raw[k]},{x for k in c for x in z[k]},rr))
            count+=1
        assert sum(len(c) for c in seen)==n
    for sig,records in groups.items():
        R=set().union(*(r[1] for r in records)); Z={(e,c) for r in records for e,j in r[2] for c in range(3)}
        for _,raw,z,rr in records:
            assert raw<=R and z<=Z and set(rr)==sig[-1]
        for tau in groups:
            if sig[:3]==tau[:3] and sig[-1]<tau[-1]:
                # The historical inclusion mask alone accepts a strict subset twice.
                strict_subsets+=1
                assert sig!=tau
assert expanded and strict_subsets
print('PASS',count,'canonical component occurrences,',expanded,'expanded initial targets,',strict_subsets,'strict old-mask overlaps removed by exact signature; not native replay')
