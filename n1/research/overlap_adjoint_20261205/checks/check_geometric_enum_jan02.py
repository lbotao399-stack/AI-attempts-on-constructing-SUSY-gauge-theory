"""Finite diagnostics: retain numbered path ids even if numeric values coincide."""
import random,itertools
r=random.Random(461901)
checks=0
for _ in range(5000):
    n=r.randrange(1,14)
    sides=sorted(r.randrange(3) for i in range(n))
    # fixed class leg numbering preserves list side, arbitrary within it
    perm=[]
    for side in range(3):
        ids=[i for i in range(n) if sides[i]==side]
        r.shuffle(ids);perm+=ids
    leg={i:j for j,i in enumerate(perm)}
    inds=list(range(n));r.shuffle(inds)
    d=[None]*n
    while inds:
        i=inds.pop()
        if inds and r.randrange(2):
            j=inds.pop();a,b=sorted((i,j));p=(r.randrange(3),r.randrange(2))
            d[a]=('send',b,p);d[b]=('accept',)
        else:
            d[i]=('open',(r.randrange(4),r.randrange(6)),r.randrange(3))
    sender={v[1]:(i,v[2]) for i,v in enumerate(d) if v[0]=='send'}
    g=[None]*n;targets={}
    for i,v in enumerate(d):
        if v[0]=='open':
            g[leg[i]]=('open',v[1][0],v[2]);targets[leg[i]]=v[1][1]
        elif v[0]=='send':
            j,p=v[1:]; a,b=leg[i],leg[j]
            if a>b:
                assert sides[i]==sides[j];a,b=b,a;p=(p[0],1-p[1])
            g[a]=('send',b,p);g[b]=('accept',)
    d0=[None]*n
    for a,v in enumerate(g):
        i=perm[a]
        if v[0]=='open':d0[i]=('open',(v[1],targets[a]),v[2])
        elif v[0]=='send':
            j,p=perm[v[1]],v[2]
            if i>j:
                assert sides[i]==sides[j];i,j=j,i;p=(p[0],1-p[1])
            d0[i]=('send',j,p);d0[j]=('accept',)
    assert d0==d
    # true component classes constant on matched pairs
    c=[r.randrange(4) for i in range(n)]
    for a,v in enumerate(g):
        if v[0]=='send':c[v[1]]=c[a]
    local=[{a:v for a,v in enumerate(g) if c[a]==q} for q in range(4)]
    for q,f in enumerate(local):
        for a,v in f.items():
            if v[0]=='send':assert v[1] in f and f[v[1]]==('accept',)
            elif v[0]=='accept':assert sum(1 for b,w in f.items() if w[0]=='send' and w[1]==a)==1
    joined=dict(itertools.chain.from_iterable(f.items() for f in local))
    assert [joined[a] for a in range(n)]==g
    checks+=1
print(checks,'ordered geometry decode/restore and component matching fiber cases PASS')
