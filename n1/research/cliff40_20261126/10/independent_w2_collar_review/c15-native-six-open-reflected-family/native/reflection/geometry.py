from itertools import product,combinations
from collections import Counter
V=list(product(range(6),repeat=4))
def step(x,a):
    q=list(x);q[a]=(q[a]+1)%6
    return tuple(q)
A={ (x,a) for x in V for a in range(4) if x[a] in (1,4) and a!=3 and x[3] in (0,3) }
G={e:set() for e in A}; ct=Counter()
for x in V:
 for a,b in combinations(range(4),2):
    E=A&{(x,a),(x,b),(step(x,b),a),(step(x,a),b)}
    ct[len(E)]+=1
    for f,g in combinations(E,2):
        G[f].add(g);G[g].add(f)
old={((0,1,0,0),1),((0,1,1,0),1),((3,4,3,3),1),((3,4,4,3),1),((3,1,1,3),1),((3,1,0,3),1)}
assert old <= A
border=set.union(*(G[e] for e in old))-old
print('old',len(old),'border',len(border),'no-touch',len(A-old-border))
components=[]
while G:
 f=next(iter(G)); todo=[f];vs={f}
 while todo:
    for g in G[todo.pop()]-vs: vs.add(g);todo.append(g)
 for g in vs:del G[g]
 components.append(vs)
print(len(A),ct,Counter(map(len,components)))
print(Counter(len({f for f in v if f[0][3]==0}) for v in components))
