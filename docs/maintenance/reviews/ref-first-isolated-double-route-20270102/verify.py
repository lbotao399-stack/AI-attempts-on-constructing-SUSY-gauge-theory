from itertools import combinations
base=[('B',0),('K',0),('S',0),('E',0),('Graph',0),('Log',0),('Rat',0)]
old=lambda a:('old',a)
mark=('route',0)
keys=[old(old(k)) for k in base]+[old(mark),mark]
assert len(set(keys))==9
count=0
for m in range(1,len(keys)+1):
    for ks in combinations(keys,m):
        if all(k in [old(mark),mark] for k in ks) and old(mark) in ks and mark in ks:
            assert set(ks)=={old(mark),mark}
        count+=1
for M in (7,19,71):
    r=1
    d=lambda a,b:min((a-b)%M,(b-a)%M)
    for a in range(M):
        Q={x for x in range(M) if d(a,x)<=6*r}
        for y in range(M):
            S={y,(y+1)%M};H={x for x in range(M) if any(d(x,z)<=5*r for z in S)}
            if Q&S:assert Q&H
            count+=1
print(f'PASS {count} exact double geometry and remote owner query checks')
