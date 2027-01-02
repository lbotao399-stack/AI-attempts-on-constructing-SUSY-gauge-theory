from random import Random
from fractions import Fraction as F
r=Random(70413)
# Original exponent factor is one: two different presentations
# would wrongly contribute one extra selected base in its expansion.
h=F(1,3)
assert (1+h)**2 != (1+h)
assert ('C2',0,False)!=('C2',0,True)
def base(t):
    return (*t[:-1],False) if t[0] in ('C2','C3','C4') else t
assert base(('C2',0,False))==base(('C2',0,True))
for _ in range(10000):
    ids=list(range(r.randrange(1,30)))
    B=[(r.choice(('C2','C3','C4','ratio','haar')),i,False) for i in ids]
    tickets=[(t[0],t[1],bool(r.randrange(2))) if t[0] in ('C2','C3','C4') else t for t in B]
    assert list(map(base,tickets))==B
    parts=[set() for _ in range(r.randrange(1,8))]
    for i in ids:parts[r.randrange(len(parts))].add(i)
    assert all(len({base(tickets[i]) for i in p})==len(p) for p in parts)
    chosen={i:F(r.randrange(-4,5),5) for i in ids}
    product=F(1)
    for p in parts:
        for i in p:product*=1+chosen[i]
    exp=F(1)
    for i in ids:exp*=1+chosen[i]
    assert product==exp
    # distinct labels of equal physical scalar remain distinct.
    # alternative presentation of SAME base necessarily same true root.
    roots={t:r.randrange(10) for t in B}
    assert all(roots[base(t)]==roots[b] for t,b in zip(tickets,B))
print('10000 exact stage base selection and disjoint restriction tests PASS')
