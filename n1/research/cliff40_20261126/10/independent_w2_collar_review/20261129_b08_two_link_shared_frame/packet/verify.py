from collections import Counter
from fractions import Fraction as F
from itertools import product

counts=Counter({0:1})
for _ in range(4):
    next_counts=Counter()
    for k,v in counts.items():
        for x in (-1,0,1):
            next_counts[k+x]+=v
    counts=next_counts
assert sum(counts.values())==3**4
assert sum(v*v for v in counts.values())==1107
same=F(sum(v*v for v in counts.values()),3**8)**4
assert same==F(41,243)**4

signs=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
def add_mean(rows):
    return tuple(sum((F(row[i],len(rows)) for row in rows),F(0)) for i in range(3))
def mul(a,b):
    return tuple(a[i]*b[i] for i in range(3))
joint=add_mean([mul(z,z) for z in signs])
independent=add_mean([mul(a,b) for a,b in product(signs,repeat=2)])
assert joint==(1,1,1)
assert independent==(0,0,0)
assert independent==mul(add_mean(signs),add_mean(signs))
print('fallback equal-offset mass conditional on both fallback:',same)
print('exact shared vs independent adjoint products:',joint,independent)
