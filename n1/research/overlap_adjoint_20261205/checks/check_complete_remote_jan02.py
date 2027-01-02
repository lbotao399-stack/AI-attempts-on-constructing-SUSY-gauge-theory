from itertools import product
import random
r=1
H=set(range(-600,601));required={(0,0)};seed={610}
def frozen(e,S):
    return any(min(abs(e[0]-s),abs(e[1]-s))<=10*r for s in S)
def query(H):
    links={(i,i+1) for i in H}|{(i-1,i) for i in H}
    nested=H|{s for i,j in links for s in range(min(i,j)-10*r,max(i,j)+10*r+1)}
    return links,nested
L,Q=query(H)
old=H.isdisjoint(seed) and all(not frozen(e,seed) for e in required)
assert old and frozen((600,601),seed) and H.isdisjoint(seed) and seed<=Q
assert not(H.isdisjoint(seed) and all(not frozen(e,seed) for e in L))
rng=random.Random(198)
for _ in range(8000):
    # arbitrary geometric core, include its own required endpoints
    H={rng.randrange(-25,26) for i in range(rng.randrange(1,10))}
    required={(i,i) for i in H}
    S={rng.randrange(-50,51) for i in range(rng.randrange(0,5))}
    L,Q=query(H); remote=H.isdisjoint(S) and not any(frozen(e,S) for e in L)
    if remote: assert H.isdisjoint(S) and not any(frozen(e,S) for e in required)
    else: assert S&Q
    variants=[b for b in (False,True) if remote or not b]
    assert len(variants)==(2 if remote else 1)
print('actual boundary counterexample and 8000 nested query / sole raw choice cases PASS')
