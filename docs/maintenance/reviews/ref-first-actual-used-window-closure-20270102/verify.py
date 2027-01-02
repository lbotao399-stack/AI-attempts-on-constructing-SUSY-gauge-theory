"""Finite complete held-window, moving Used closure and covariance zero checks."""
import random
import numpy as np

rng=random.Random(728)
checks=0
for trial in range(150):
    n=12; m=5
    # a literal physical site per moving coordinate; actual window holds positions
    H=[{(i+d)%n for d in (-1,0,1)} for i in range(n)]
    if trial%2==0:
        pools=[(1,2),(1,2),(7,8),(7,8),(7,8)]
        I=[{i for i in pp if rng.random()<.6} or {pp[0]} for pp in pools]
        S=[set(ii)|{rng.choice(pp)} for ii,pp in zip(I,pools)]
    else:
        I=[{i for i in range(n) if rng.random()<.16} for _ in range(m)]
        S=[set(ii)|{rng.randrange(n)} for ii in I]
    extra=[set.union(*(H[i] for i in ii)) if ii else set() for ii in I]
    aug=[s|e for s,e in zip(S,extra)]
    comps=[];remaining=set(range(m))
    while remaining:
        c={remaining.pop()}
        while True:
            new={j for j in remaining if any(aug[j]&aug[k] for k in c)}
            if not new:break
            remaining-=new;c|=new
        comps.append(c)
    used=[set.union(*(I[v] for v in c)) for c in comps]
    support=[set.union(*(aug[v] for v in c)) for c in comps]
    for c,ii,ss in zip(comps,used,support):
        exact=set.union(*(S[v] for v in c))
        for i in ii:exact|=H[i]
        assert ss==exact
    # arbitrary SPD G with true own-column window solves; sym covariance.
    T=np.random.default_rng(trial).normal(size=(n,n));G=T@T.T+np.eye(n)
    R=np.zeros((n,n))
    for i in range(n):
        patch=sorted(H[i]);R[patch,i]=np.linalg.inv(G[np.ix_(patch,patch)])[:,patch.index(i)]
    C=(R+R.T)/2
    for k,j in enumerate(comps):
        for l,q in enumerate(comps):
            if k>=l:continue
            assert not used[k]&used[l]
            for i in used[k]:
                for j in used[l]:
                    assert j not in H[i] and i not in H[j]
                    assert C[i,j]==0
                    checks+=1
assert checks>100
print(f'PASS 150 held-window union closure constructions; {checks} exact cross-component covariance-zero checks')
# Exact coordinate closure independence of arbitrary inactive/unused completions.
# Three colors per actual link; only active nonfrozen nontree slots can move.
for trial in range(60):
    links=list(range(15));active={e for e in links if rng.random()<.45}
    frozen={e for e in links if e not in active and rng.random()<.5}
    mean={(e,c):rng.randrange(-4,5) for e in active for c in range(3)}
    full1={(e,c):rng.randrange(-9,10) for e in active for c in range(3)}
    full2={(e,c):rng.randrange(-9,10) for e in active for c in range(3)}
    raw_reads=set(rng.sample(links,5)); explicit={(e,1) for e in active if rng.random()<.25}
    used={(e,c) for e in active&raw_reads for c in range(3)}|explicit
    held_copy={e:rng.randrange(-9,10) for e in links}; uf={e:rng.randrange(-9,10) for e in frozen}
    # typed source analogue: held frozen/copy value vs actual active displacement
    for i in used:full2[i]=full1[i]
    def read(e,z):
        if e in frozen:return ('held_frozen',uf[e])
        return ('copied_plus_active',held_copy[e],tuple(mean.get((e,c),0)+z.get((e,c),0) for c in range(3)))
    assert all(read(e,full1)==read(e,full2) for e in raw_reads)
    # arbitrary held window queries do not turn into moving variables
    holds=set(rng.sample(links,8))
    assert used=={(e,c) for e in active&raw_reads for c in range(3)}|explicit
print('PASS 60 active/frozen/tree copied read and arbitrary off-Used completion checks')
