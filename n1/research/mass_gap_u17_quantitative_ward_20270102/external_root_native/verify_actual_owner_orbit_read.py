from random import Random
rng=Random(81720)
for _ in range(1000):
    # original signed list/site/spin fibers; coordinate color deliberately erased
    n=rng.randrange(1,20)
    s=[(rng.randrange(3),rng.randrange(2),rng.randrange(3),rng.randrange(4)) for i in range(n)]
    own=[rng.randrange(5) for i in range(n)]
    reads=[[(rng.randrange(4),rng.randrange(25)) for k in range(rng.randrange(8))] for i in range(n)]
    def sat(r,L):
        return {e for j in range(n) if any(own[i]==r and s[i]==s[j] for i in range(n)) for e in L[j]}
    A=[sat(r,reads) for r in range(5)]
    assert set.union(*A)=={e for l in reads for e in l}
    for j in range(n):
        assert set(reads[j])<=A[own[j]]
    perm=list(range(n))
    for c in set(s):
        ind=[i for i in range(n) if s[i]==c]
        jp=ind.copy();rng.shuffle(jp)
        for a,b in zip(ind,jp):perm[a]=b
    assert A==[sat(r,[reads[j] for j in perm]) for r in range(5)]
print('PASS 1000 actual signed site/spin/list orbit dependency saturations, original global read equality and permutation invariance')
