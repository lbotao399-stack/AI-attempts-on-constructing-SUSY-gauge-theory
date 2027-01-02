from itertools import combinations
from random import Random
rng=Random(20270102)
nchecks=0
def decode(full, requested, words):
    chosen=[]
    for own,label in words:
        js=[j for j,vals in enumerate(full) if vals[0]==own and own in requested]
        if len(js)!=1:return None
        j=js[0]
        ks=[i for i,x in enumerate(full[j][1]) if x==label]
        if len(ks)!=1:return None
        chosen.append((j,ks[0]))
    if len({j for j,i in chosen})!=len(chosen):return None
    if {j for j,i in chosen}!={j for j,v in enumerate(full) if v[0] in requested}:return None
    return sorted(chosen)
for n in range(9):
    full=[(frozenset([3*j,3*j+1]),[('id',j),('other',j,0),('other',j,1)]) for j in range(n)]
    for k in range(n+1):
        for ranks in combinations(range(n),k):
            requested={full[j][0] for j in ranks}
            choice={j:rng.randrange(3) for j in ranks}
            words=[(full[j][0],full[j][1][choice[j]]) for j in ranks];rng.shuffle(words)
            assert decode(full,requested,words)==[(j,choice[j]) for j in ranks]
            nchecks+=1
            if words:
                assert decode(full,requested,words[:-1]) is None
                assert decode(full,requested,words+[words[0]]) is None
                assert decode(full,requested,[(words[0][0],('missing',))]+words[1:]) is None
                j=ranks[0]; dup=list(full); dup[j]=(full[j][0],full[j][1]+[full[j][1][choice[j]]])
                assert decode(dup,requested,words) is None
                nchecks+=4
# Auxiliary observer-positive outsider has disjoint footprint and does
# not belong to local owner set: event can be valid.
local_owner=frozenset({2}); queried={2,9}; positives={2,9}
assert local_owner<=positives and positives!=local_owner and local_owner.isdisjoint({9})
print(f'PASS {nchecks+1} finite exact indexing checks')
