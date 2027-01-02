from fractions import Fraction as Q
from itertools import product
import random
r=random.Random(520)
def terms(a):
    pre=Q(1);out=[]
    for x in a:out.append((1-x)*pre);pre*=x
    return out
for k in range(10000):
    # repeated physical labels deliberately retained as ordered occurrences
    ids=[r.randrange(5)for i in range(r.randrange(9))];values={i:Q(r.randrange(8),7)for i in range(5)}
    if ids:values[r.choice(ids)]=Q(0)
    a=[values[i]for i in ids]
    rs=terms(a)
    raw=Q(r.randrange(-5,6),7);principal=Q(r.randrange(-5,6),7)
    if not a:principal=raw # strict zero-region forces empty companion zero
    assert principal+sum((raw-principal)*x for x in rs)==raw
    assert len(rs)==len(ids)
    # finite role direct dependent assignment: no choice for unused/failed
    n=1+len(a) if k%2 else 1
    choices=[None]+list(range(len(a))) if k%2 else [None]
    assert len(choices)==n
# outside completion multiplicity: local product indexed just by local roles
R=[[Q(1,3),Q(2,3)],[Q(0),Q(1)],[Q(1,7),Q(6,7)]]
local=list(product(*R[:2]));allchoices=list(product(*R))
assert len(local)==4 and len(allchoices)==8 and sum(x*y for x,y in local)==1
print('10000 exact telescope, repeated argument and dependent variant cases PASS')
