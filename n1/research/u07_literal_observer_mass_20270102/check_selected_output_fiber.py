#!/usr/bin/env python3
"""Finite exact structural diagnostics of the selected output-site
allocation. Includes complete projected support and literal output
tokens (not just surviving letters); no physical gauge simulation."""
from itertools import combinations,product
from random import Random
from collections import defaultdict

def components(supports):
    n=len(supports)
    parent=list(range(n))
    def find(i):
        while i!=parent[i]:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    for i,j in combinations(range(n),2):
        if supports[i]&supports[j]:
            parent[find(j)]=find(i)
    return [find(i) for i in range(n)]

def allocation(supports,opens,requested):
    c=components(supports)
    Q=defaultdict(set)
    for i,S in enumerate(supports):
        Q[c[i]].update(S)
    for u,v in combinations(sorted(Q),2):
        assert Q[u].isdisjoint(Q[v])
    for i,o in opens:
        assert o[0] in Q[c[i]]
    for (i,x),(j,y) in combinations(opens,2):
        if x[0]==y[0]:
            assert c[i]==c[j]  # even if x,y signed keys differ
    # Each output key is covered by at most one complete support.
    options=[tuple(k for k,S in Q.items() if z[0] in S) for z in requested]
    assert all(len(o)<=1 for o in options)
    if any(not o for o in options):
        return 0
    # The full Cartesian product has exactly one supported assignment;
    # test directly rather than inferring a cardinal bound from degrees.
    candidates=list(product(*options))
    assert len(candidates)==1
    f=defaultdict(set)
    for z,k in zip(requested,candidates[0]): f[k].add(z)
    for k,S in Q.items():
        assert f[k]=={z for z in requested if z[0] in S}
    assert set().union(*f.values())==set(requested)
    return 1

def main():
    rng=Random(17012); tests=good=nonzero_cases=collisions=outside=joined=0
    for _ in range(5000):
        n=rng.randint(1,8)
        # Complete support includes deleted/frozen/repair sites even
        # when no open is emitted there, and each actual output token.
        S=[set(rng.sample(range(20),rng.randint(0,4))) for _ in range(n)]
        post=[]; wick=[]
        for i in range(n):
            # Actual selected D role emits exactly its two signed coarse
            # endpoints (closed SLog and none emit no output).
            if rng.randrange(2):
                for sign in (0,1):
                    z=(rng.randrange(20),sign,rng.randrange(4),rng.randrange(3))
                    post.append((i,z)); S[i].add(z[0])
            for _ in range(rng.randint(0,3)):
                z=(rng.randrange(20),rng.randrange(2),rng.randrange(4),rng.randrange(3))
                wick.append((i,z)); S[i].add(z[0])
        ops=post+wick  # true post-role list before selected Wick word
        word=[z for _,z in ops]
        emitted=set(word)
        if len(word)!=len(emitted): collisions+=1
        else:
            nonzero_cases+=1
        # If a word has no collision, this is its single canonical
        # exterior target support (the scalar pre-factor is irrelevant).
        # In a collision case it may be zero; allocation uniqueness
        # still holds on the supported target set.
        A=tuple(sorted(emitted))
        assert allocation(S,ops,A)==1; tests+=1;good+=1
        absent=(100,0,0,0)
        assert allocation(S,ops,A+(absent,))==0;tests+=1;outside+=1
        for (i,x),(j,y) in combinations(ops,2):
            if i!=j and x[0]==y[0] and x!=y:
                joined+=1
    # A particular signed color/spin mismatch still joins coarse site.
    S=[{0},{0}]
    A=((0,0,0,0),(0,1,3,2))
    assert allocation(S,[(0,A[0]),(1,A[1])],A)==1
    # Without actual endpoint tokens a D role and Wick owner could
    # incorrectly remain disjoint while emitting different keys on
    # the same physical site. Attaching the exact outputs restores
    # the required true graph join.
    assert components([{1},{2}])[0]!=components([{1},{2}])[1]
    assert components([{1,0},{2,0}])[0]==components([{1,0},{2,0}])[1]
    print(f"PASS {tests} exact supported/uncovered output allocation cases ({good} covered,{outside} uncovered)")
    print(f"PASS {joined} shared physical coarse-site/different signed-key inter-owner joins")
    print(f"PASS {nonzero_cases} collision-free and {collisions} repeated-signed-key exterior words handled")
    print("PASS literal D post-output endpoints included before graph, SLog/none scalar only")
    print("Scope: structural finite diagnostic on complete selected graph site tokens; no native replay or RG claim.")

if __name__=="__main__":
    main()
