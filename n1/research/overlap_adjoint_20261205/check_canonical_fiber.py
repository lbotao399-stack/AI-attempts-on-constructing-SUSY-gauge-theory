from random import Random
r=Random(120715)
for _ in range(10000):
    A=sorted(r.sample(range(100),r.randrange(18)))
    C=sorted(r.sample(range(100),r.randrange(18)))
    word=[(0,a) for a in A]+[(1,c) for c in C]
    n=len(word)
    own=[r.randrange(5) for _ in word]
    # Exact original physical join: selected sender and target same completed component
    d=[]
    for i,x in enumerate(word):
        js=[j for j in range(n) if own[j]==own[i]]
        if r.randrange(2):
            j=r.choice(js)
            d.append(('send',j,('dependentPath',word[i],word[j],r.randrange(10))))
        else:
            d.append(('open',r.randrange(50),('path',word[i],r.randrange(10))))
    for k in range(5):
        ix=[i for i in range(n) if own[i]==k]
        labels=[(word[i], (d[i][0],word[d[i][1]],d[i][2]) if d[i][0]=='send' else d[i]) for i in ix]
        r.shuffle(labels) # per-key record flatten may not be slot order
        Al=sorted({a for ((tag,a),c) in labels if tag==0})
        Cl=sorted({a for ((tag,a),c) in labels if tag==1})
        local=[(0,a) for a in Al]+[(1,c) for c in Cl]
        assert local==[word[i] for i in ix]
        emb=[word.index(x) for x in local]
        assert all(a<b for a,b in zip(emb,emb[1:]))
        lookup=dict(labels)
        for j,i in enumerate(emb):
            v=lookup[local[j]]
            if v[0]=='send':
                dst=local.index(v[1])
                assert emb[dst]==d[i][1]
                assert v[2]==d[i][2]
            else: assert v==d[i]
print('10000 exact canonical local two-list and dependent physical target-label roundtrips PASS')
