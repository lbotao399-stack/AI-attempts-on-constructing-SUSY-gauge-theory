"""Finite exact dependency checks (not an actual physical source proof)."""
import itertools, random
R=random.Random(20270102)
L,m=3,3
n=L*m
C=list(itertools.product(range(m), repeat=4))
F=list(itertools.product(range(n), repeat=4))
def advance(x,a,N):
    return tuple((t+(i==a))%N for i,t in enumerate(x))
def parent(x):
    return tuple(((t+(L-1)//2)//L)%m for t in x)
def dist(x,y):
    return max(min((a-b)%m,(b-a)%m) for a,b in zip(x,y))
# Literal positive coarse typed seeds use their real incident sites.
seeds={}
for x in F[::17]:
    for a,b in itertools.combinations(range(4),2):
        seeds[(0,x,a,b)]={parent(y) for y in [x,advance(x,a,n),
            advance(x,b,n),advance(advance(x,a,n),b,n)]}
for x in C:
    for a in range(4):
        seeds[(1,x,a)]={x,advance(x,a,m)}
    seeds[(2,x)]={x}
keys=list(seeds)
links=[(x,a) for x in F[::11] for a in range(4)]
for _ in range(100):
    tested=R.sample(links,7)
    tree={e:R.choice([True,False]) for e in tested}
    # integer radius here is one exact coarse bond; no physical scale claim
    balls={e:{y for y in C if dist(parent(e[0]),y)<=1 or
        dist(parent(advance(e[0],e[1],n)),y)<=1} for e in tested}
    q=set.union(*balls.values())
    reverse={s for s in seeds if seeds[s]&q}
    selected=set(R.sample(keys,30))
    outside=[s for s in keys if s not in reverse]
    changed=(selected&reverse)|set(R.sample(outside,min(30,len(outside))))
    def frozen(se,e):
        return not tree[e] and any(seeds[s]&balls[e] for s in se)
    assert all(frozen(selected,e)==frozen(changed,e) for e in tested)
    frozen_raw={e for e in tested if frozen(selected,e)}
    active={e for e in tested if not tree[e] and not frozen(selected,e)}
    base=set(R.sample(tested,3))
    z=set(R.sample(tested,2))
    assert ((base|z|frozen_raw)&active)==((base|z)&active)
print("PASS: 100 exact 4D finite seed-mask and frozen no-new-active closure checks")
