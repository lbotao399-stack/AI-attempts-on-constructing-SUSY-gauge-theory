from random import Random
rng=Random(116)
def U(xs):
    out=set()
    for x in xs:out|=x
    return out
for _ in range(500):
    n=24
    col={i:{i,(i+1)%n,(i-1)%n} for i in range(n)}
    inc={i:{(i+j)%n for j in range(-2,4)} for i in range(n)}
    tokens=[{(rng.choice(('raw','col','inc')),rng.randrange(n)) for j in range(12)} for i in range(5)]
    guards=[{rng.randrange(n) for _ in range(5)} for i in range(5)]
    def decode(rs,g):
        return g|{i for t,i in rs if t=='raw'}|U(col[i] for t,i in rs if t=='col')|U(inc[i] for t,i in rs if t=='inc')
    assert decode(U(tokens),U(guards))==U(decode(r,g) for r,g in zip(tokens,guards))
    # redistribute actual path token sets among same-site owner labels
    perm=list(range(len(tokens)));rng.shuffle(perm)
    assert U(decode(tokens[i],guards[i]) for i in range(5))==U(decode(tokens[perm[i]],guards[i]) for i in range(5))

def check(m,L,R,Q,trials):
    n=m*L; parent=lambda x:((x+(L-1)//2)//L)%m
    ends=[(parent(e),parent((e+1)%n)) for e in range(n)]
    def neighborhood(T,r):return {(x+d)%m for x in T for d in range(-r,r+1)}
    def rem(T):
        H=neighborhood(T,R)
        E={e for e,(a,b) in enumerate(ends) if a in H or b in H}
        Qs=H|neighborhood(U(set(ends[e]) for e in E),Q)
        return H,E,Qs
    for _ in range(trials):
        Ts=[{rng.randrange(m) for k in range(2)} for i in range(3)]
        allT=U(Ts)
        H,E,K=rem(allT)
        pieces=[rem(t) for t in Ts]
        assert (H,E,K)==tuple(U(p[j] for p in pieces) for j in range(3))
        assert K<=neighborhood(allT,R+Q+1)
        seeds={rng.randrange(m) for i in range(2)}
        frozen={e for e,(a,b) in enumerate(ends) if neighborhood({a,b},Q)&seeds and e%L!=0}
        test=lambda p:not(p[0]&seeds) and not(p[1]&frozen)
        assert test((H,E,K))==all(test(p) for p in pieces)
        if not test((H,E,K)):assert seeds&K
check(31,3,6,2,100)
check(1703,3,600,10,4)
# Literal boundary nested failure: seed outside outer query, but inside tested endpoint's 10r halo.
m=2001;L=3;r=1;n=m*L
parent=lambda x:((x+(L-1)//2)//L)%m
H={d%m for d in range(-600,601)}
seed=610
assert seed not in H
assert any((parent(e) in H or parent((e+1)%n) in H) and (parent(e)==600 or parent((e+1)%n)==600) and e%L!=0 for e in range(n))
assert seed-600==10
print('PASS 500 exact raw decoder union/redistribution, 104 complete remote union and nested seed queries, literal 600r/10r boundary')
