from itertools import product, combinations
from fractions import Fraction as F
def root(par,x):
    while x!=par[x]:
        x=par[x]
    return x
ndef=0
for n in (1,2,3,5,11):
    for base in product(range(n), repeat=4):
        for a,b in combinations(range(4),2):
            corners=[]
            for s,t in product((0,1),repeat=2):
                x=list(base);x[a]=(x[a]+s)%n;x[b]=(x[b]+t)%n
                corners.append(tuple(x))
            for x,y in product(corners,repeat=2):
                d=max(min((v-u)%n,(u-v)%n) for u,v in zip(x,y))
                assert d<=1
                ndef+=1
# Connected graph with exact B halo vertices and complete reads.
# Several occurrences may test the same flagged face via distinct
# corners; distinct flagged face packets across Gamma have no double price.
ncase=0
for masks in product(range(1,16),repeat=3):
    # Two distant owners, each with 4 distinct bad-site corners.
    # First three read arbitrary nonempty subsets of first face.
    # Fourth reads second face, fifth can connect both via real shared read.
    for bridge in (False,True):
        reads=[{i for i in range(4) if m>>i&1} for m in masks]+[{5}]
        if bridge:reads+=[{3,4}]
        reads += [set(range(4)),set(range(4,8))]
        par=list(range(len(reads)))
        for i,j in combinations(range(len(reads)),2):
            if reads[i]&reads[j]:par[root(par,i)]=root(par,j)
        packets={}
        for q,face in enumerate((set(range(4)),set(range(4,8)))):
            comps={root(par,i) for i,s in enumerate(reads) if s&face}
            assert len(comps)==1
            packets.setdefault(next(iter(comps)),set()).add(q)
        assert sum(sum((F(q+1,7) for q in p),F(0)) for p in packets.values())==F(3,7)
        ncase+=1
print(f'periodic incident pairs exact {ndef}; complete graph unique packet cases {ncase}')
