import random
r=random.Random(715)
for _ in range(10000):
    n=r.randrange(1,8)
    csites=[{100*c+j for j in range(10)} for c in range(n)]
    K=[(r.randrange(n),None)for i in range(r.randrange(1,14))]
    K=[(c,set(r.sample(sorted(csites[c]),r.randrange(1,5)))) for c,_ in K]
    flags=[set(r.sample(sorted(X),r.randrange(1,len(X)+1))) for _,X in K]
    F=[(c,set(r.sample(sorted(csites[c]),4)))for c in range(n) for i in range(r.randrange(4))]
    g=all(not(X&Y)for i,(c,X)in enumerate(K)for _,Y in K[i+1:]) and all(all(any(x in Q for _,Q in F)for x in D)for D in flags)
    local=all(all(not(X&Y)for i,(d,X)in enumerate(K)if d==c for e,Y in K[i+1:]if e==c) and all(all(any(e==c and x in Q for e,Q in F)for x in D)for (d,X),D in zip(K,flags) if d==c)for c in range(n))
    assert g==local
    for c,S in enumerate(csites):
      for x in S:
        assert any(x in X for _,X in K)==any(d==c and x in X for d,X in K)
print('10000 exact original support conflicts / flag incidence / q projection cases PASS')
