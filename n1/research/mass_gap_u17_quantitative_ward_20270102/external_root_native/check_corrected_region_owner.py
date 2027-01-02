from random import Random
from itertools import product
r=Random(200703)
def run(n,L,seeds,pads):
    # periodic 2D diagnostic: same endpoint/plaquette overlap mechanism
    # as 4D proof (all directions), no numerical equality filter.
    fine=n*L
    def p(x): return tuple(((t+L//2)//L)%n for t in x)
    def d(x,y): return max(min((a-b)%n,(b-a)%n) for a,b in zip(x,y))
    def add(x,i,a):return tuple((v+(a if j==i else 0))%fine for j,v in enumerate(x))
    def anchors(e):
        x,i=e;j=1-i
        return {p(x),p(add(x,i,1)),p(add(x,j,-1))}
    h=[{x for x in product(range(n),repeat=2) if d(x,s)<=3} for s in seeds]
    P=list(range(len(seeds)))
    def find(i):
        while P[i]!=i:i=P[i]
        return i
    def join(i,j):P[find(i)]=find(j)
    for i,j in product(range(len(seeds)),repeat=2):
        if h[i]&h[j]:join(i,j)
    who={}
    for i,pad in enumerate(pads):
        for e in pad:
            assert anchors(e)<=h[i]
            who.setdefault(e,[]).append(i)
    for e,is_ in who.items():
        assert len({find(i) for i in is_})==1
    for e,f in product(who,repeat=2):
        if anchors(e)&anchors(f):assert find(who[e][0])==find(who[f][0])
    groups={}
    for e,is_ in who.items():groups.setdefault(find(is_[0]),set()).add(e)
    assert sum(map(len,groups.values()))==len(who)
    assert set().union(*groups.values())==set(who) if groups else not who
    return len(who)
total=0
for _ in range(220):
    n=r.randrange(10,19);L=r.choice((3,5));seeds=[(r.randrange(n),r.randrange(n)) for _ in range(r.randrange(1,7))]
    pads=[]
    for x,y in seeds:
        pad=set()
        for _ in range(12):
            u=((x*L+r.randrange(-L,L+1))%(n*L),(y*L+r.randrange(-L,L+1))%(n*L))
            pad.add((u,r.randrange(2)))
        pads.append(pad)
    total+=run(n,L,seeds,pads)
print('PASS 220 periodic declared-pad owner partitions,',total,'stored links')
