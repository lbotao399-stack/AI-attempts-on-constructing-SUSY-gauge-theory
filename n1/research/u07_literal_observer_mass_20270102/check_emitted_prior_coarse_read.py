"""Exact structural dependence and integer lift diagnostics; not gauge data."""
from random import Random
from itertools import product
rng=Random(721)
cnt=0
for L,m in product([3,5,7],[3,5]):
    n=L*m
    for _ in range(600):
        x=[rng.randrange(-3*n,4*n) for _ in range(4)]
        p=lambda y:[(v+(L-1)//2)//L for v in y]
        old=p(x);steps=[]
        y=x[:]
        for _ in range(40):
            a=rng.randrange(4);sg=rng.choice([-1,1]);prev=p(y)
            y[a]+=sg; nxt=p(y)
            delta=[b-c for b,c in zip(nxt,prev)]
            assert all(v==0 for i,v in enumerate(delta) if i!=a)
            assert delta[a] in (0,sg)
            steps.append(delta)
            cnt+=1
        assert [sum(v[i] for v in steps) for i in range(4)]==[a-b for a,b in zip(p(y),old)]
        yf=[a%n for a in y]; w=[(a-b)//n for a,b in zip(y,yf)]
        assert p(y)==[a+m*b for a,b in zip(p(yf),w)]
# A held field's structural read projection on toy symbolic values, no
# physical SU2 numerical model is inferred.
L=3;n=9;m=3
raw={(0,0),(1,0),(4,0),(7,0)}
frozen={(4,0)}
cross=lambda e:(e[0]+(L-1)//2)%L==L-1
parent=lambda e:((e[0]+(L-1)//2)//L%m,e[1])
rep={parent(e) for e in raw-frozen if cross(e)}
mean={(2,1)};uf={(0,1)};guards={(1,2)}
H=rep|mean|uf|guards
all_links=list(product(range(m),range(4)))
V={e:rng.randrange(100) for e in all_links}
def raw_value(e,v):
    if e in frozen:return ('UF',tuple(v[a] for a in sorted(uf)))
    return ('active_or_tree',tuple(v[a] for a in sorted(mean)),v[parent(e)] if cross(e) else 'identity')
def val(v):return tuple(raw_value(e,v) for e in sorted(raw)),tuple(v[a] for a in sorted(guards))
for k in range(50):
    W={e:V[e] if e in H else rng.randrange(100) for e in all_links}
    assert val(V)==val(W)
# Demonstrate all three actual types of missing held source are meaningful.
for source in (rep,mean,uf,guards):
    h=next(iter(source))
    W=dict(V); W[h]+=1
    assert val(W)!=val(V)
# Next structural projection carries only prior held links and projected sites,
# never tokens whose numerical variables were integrated out.
X={(0,0),(0,1),(1,0)}
old=[('coarse',e) for e in H]+[('coarseSite',s) for s in X]
old += [('raw',(7,3)),('column',(8,2)),('fineSite',(6,0)),('incoming',(5,1))]
new=[('raw',v) if k=='coarse' else ('fineSite',v) for k,v in old if k in ('coarse','coarseSite')]
assert {v for k,v in new if k=='raw'}==H
assert {v for k,v in new if k=='fineSite'}==X
print(f"{cnt} actual integer parent-step/lift checks, 50 held closure tests, 4 missing-source counterexamples, exact retained projection")
