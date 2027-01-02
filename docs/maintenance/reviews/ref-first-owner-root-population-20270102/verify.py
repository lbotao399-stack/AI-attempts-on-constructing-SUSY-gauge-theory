from collections import Counter, deque
from itertools import combinations,product
count=0
for L,M in [(3,2),(5,3),(7,4),(3,11)]:
    N=L*M
    for cut in range(N):
        f=Counter((((((x+2*N-1)//2)%N-cut-1)%N+(L-1)//2)//L)%M for x in range(2*N))
        assert set(f.values())=={2*L} and len(f)==M
        count+=2*N
# Connected set DFS encoding, fixed neighbor labels on periodic cycle+extra types.
for N in [3,4]:
    V=list(product(range(N),range(2)))
    adj={x:sorted(y for y in V if y!=x and min((y[0]-x[0])%N,(x[0]-y[0])%N)<=1) for x in V}
    D=max(map(len,adj.values()))
    root=(0,0);enc=set();counts=Counter()
    for m in range(1,len(V)+1):
        for rest in combinations([x for x in V if x!=root],m-1):
            S={root,*rest}; seen={root};qu=deque([root]);children={x:[] for x in S}
            while qu:
                x=qu.popleft()
                for y in adj[x]:
                    if y in S and y not in seen:
                        seen.add(y);qu.append(y);children[x].append(y)
            if seen!=S:continue
            def walk(x):
                out=[]
                for y in children[x]:out += [adj[x].index(y)]+walk(y)+[adj[y].index(x)]
                return out
            code=tuple(walk(root)); assert len(code)==2*(m-1) and code not in enc
            enc.add(code);counts[m]+=1
            pos=root;visited={root}
            for j in code:pos=adj[pos][j];visited.add(pos)
            assert visited==S and pos==root
            count+=1
    assert all(v<=D**(2*(m-1)) for m,v in counts.items())
print(f'PASS {count} exact parent fiber and typed DFS population checks')
