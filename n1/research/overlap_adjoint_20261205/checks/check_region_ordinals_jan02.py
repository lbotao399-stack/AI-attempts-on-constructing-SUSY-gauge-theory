import itertools,random,math
r=random.Random(108)
count=0
for _ in range(3000):
    # actual reversal explicit, repeated values and empty choices
    rs=[[r.randrange(3) for i in range(r.randrange(4))]for j in range(r.randrange(6))][::-1]
    N=math.prod(map(len,rs));full=list(itertools.product(*(range(len(x)) for x in rs)))
    assert len(full)==N
    k=r.randrange(2) if not rs else r.randrange(1<<len(rs))
    selected=[i for i in range(len(rs))if k&(1<<i)]
    complement=[i for i in range(len(rs))if i not in selected]
    direct=set(itertools.product(*(range(len(rs[i]))for i in selected)))
    local=set()
    for j,t in enumerate(full):
        rank=sum(v*math.prod(len(x) for x in rs[i+1:])for i,v in enumerate(t))
        assert rank==j
        q=j;u=[]
        for i,row in enumerate(rs):
            w=math.prod(len(x)for x in rs[i+1:]);a,q=divmod(q,w);u.append(a)
        assert tuple(u)==t
        l=tuple(t[i]for i in selected);o=tuple(t[i]for i in complement)
        rec=dict(zip(selected,l))|dict(zip(complement,o));assert tuple(rec[i]for i in range(len(rs)))==t
        local.add(l);count+=1
    assert local<=direct
    if full:assert local==direct
print(count,'ordered regional ordinal decode, restriction and reassembly cases PASS')
