import random,itertools
rng=random.Random(1321)
for n in range(3,15):
    for _ in range(200):
        u=[rng.randrange(n) for _ in range(4)]; v=[rng.randrange(n) for _ in range(4)]; j=rng.randrange(4)
        end=v.copy();end[j]=(end[j]+1)%n
        def route(dst):
            z=[(dst[i]-u[i])%n for i in range(4)]
            z=[a if 2*a<n else a-n for a in z]
            return [(i,1 if a>=0 else -1) for i,a in enumerate(z) for _ in range(abs(a))]
        r=route(v); m0=len(r);w=r+[(j,1)]+[(a,-s) for a,s in reversed(route(end))]
        m=len(w);assert m<=2*m0+2
        swaps=0; maxloop=0
        while True:
            p=next((p for p in range(len(w)-1) if w[p][0]>w[p+1][0]),None)
            if p is None:break
            swaps+=1;maxloop=max(maxloop,2*p+4);w[p],w[p+1]=w[p+1],w[p]
        assert swaps<=m*(m-1)//2 and maxloop<=2*m
        net=[sum(s for a,s in w if a==i) for i in range(4)]
        assert all(a%n==0 for a in net)
        wind=sum(abs(a)//n for a in net);assert wind<=m//n
        if wind: assert wind==1 and net[j]==n and m0>=(n-1)//2
        assert swaps+wind<=m*m+m+1
        assert max(maxloop, n if wind else 0)<=4*m0+4
print('PASS 2400 actual four-dimensional periodic shortest-route/bubble/winding length and count fixtures')
