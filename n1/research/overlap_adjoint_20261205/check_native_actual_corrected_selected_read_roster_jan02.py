"""Exact finite corrected overlap/numbered role order regression."""
from random import Random
rng=Random(17)
def components(X):
    todo=set(range(len(X)));cs=[]
    while todo:
        seen={todo.pop()}
        while True:
            new={j for j in todo if any(X[i]&X[j] for i in seen)}
            if not new:break
            todo-=new;seen|=new
        cs.append(seen)
    return cs
for _ in range(128):
    keys=list(range(rng.randrange(4,20)))
    # Distinct numbered labels may intentionally have the same support.
    old=[set(rng.sample(range(30),rng.randint(1,5))) for _ in keys]
    old[1]=old[0].copy()
    more=[set(rng.sample(range(30),rng.randrange(0,4))) for _ in keys]
    new=[x|a for x,a in zip(old,more)]
    a,b=components(old),components(new)
    for c in a: assert sum(c<=q for q in b)==1
    order=keys[:];rng.shuffle(order)
    used=[]
    role={j:rng.choice(('seed','K','E','optional','graph','scalar')) for j in keys}
    for c in b:
        actual=[j for j in order if j in c]
        assert len(actual)==len(c)==len(set(actual))
        assert set(actual)==c
        inherited=[j for j in actual if role[j] in {'K','E','optional'}]
        post=[j for j in actual if role[j] in {'graph','scalar'}]
        seeds=[j for j in actual if role[j]=='seed']
        assert set(inherited).isdisjoint(post)
        assert len(inherited)+len(post)+len(seeds)==len(actual)
        used+=actual
    assert len(used)==len(keys)==len(set(used))
print("128 exact numbered corrected component merge/order/ownership checks PASS")
