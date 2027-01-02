from random import Random
from itertools import product
from fractions import Fraction as F
from collections import Counter
import math
r=Random(200707)
def pair(x,y):return x[0]!=y[0] and x[1]==y[1]
def step(q,b,i):
    x,y=q[:2]
    return (y if pair(x,i) else None) if b else (x if pair(y,i) else None)
def routes_back(qs, inp,k):
    P=[((inp,),())]
    for _ in range(k):
        P=[((o,)+slots,((j,b),)+steps) for slots,steps in P
           for j,q in enumerate(qs) for b in (False,True)
           for o in [step(q,b,slots[0])] if o is not None]
    return P
def routes_matrix(qs,inp,k,slots):
    # Exhaustive original matrix-power intermediate slot and branch labels.
    P=[]
    for slots0 in product(slots,repeat=k):
        ss=slots0+(inp,)
        for steps in product(tuple(product(range(len(qs)),(False,True))),repeat=k):
            if all(step(qs[j],b,ss[i+1])==ss[i] for i,(j,b) in enumerate(steps)):
                P.append((ss,steps))
    return P
def val(qs,path):
    c=F(1)
    for j,b in path[1]:c*=qs[j][2]*(-1 if b else 1)
    return c/math.factorial(len(path[1]))
checks=0
for _ in range(120):
    slots=tuple(product((0,1),range(2)))
    qs=[]
    kind=r.randrange(2)
    for j in range(3):
        i,k=r.randrange(2),r.randrange(2)
        if kind: x,y=(0,i),(1,k)
        else:
            sign=r.randrange(2);x,y=(sign,i),(sign,k)
        qs.append((x,y,F(r.randrange(-2,3),3)))
    inp=r.choice(slots)
    for k in range(4):
        p=routes_back(qs,inp,k);q=routes_matrix(qs,inp,k,slots)
        assert Counter(p)==Counter(q)
        assert sum(map(lambda a:val(qs,a),p))==sum(map(lambda a:val(qs,a),q))
        assert len(p)==len(set(p))
        checks+=1
# Structural P4 of whole rotation: preserve opposite ±2 pair choices
# whose joint charge is 0; filtering separately would lose them.
plus=((0,0),(0,1));minus=((1,1),(1,0))
p4=lambda word:sum(1 if s[0]==0 else -1 for q in word for s in q)%4==0
assert not p4([plus]) and not p4([minus]) and p4([plus,minus])
# Distinct raw path ordinals may have identical zero/equal numerical coefficient.
qs=[((0,0),(1,0),F(0)),((0,0),(1,0),F(0))]
assert len(routes_back(qs,(1,0),1))==2
# Exact identity case: one empty selected term through each finite ordered word roster.
for t in range(9):
    assert sum(1 for k in range(t+1) for w in product((),repeat=k))==1
print('PASS',checks,'exact backward CAR vs exhaustive native matrix route cases; P4 whole-word and empty/equal labels')
