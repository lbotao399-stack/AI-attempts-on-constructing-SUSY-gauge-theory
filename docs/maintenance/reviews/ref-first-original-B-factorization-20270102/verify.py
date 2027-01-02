from fractions import Fraction as F
from itertools import combinations,product
def components(support):
    p=list(range(len(support)))
    def get(i):
        while i!=p[i]:i=p[i]
        return i
    for i,j in combinations(range(len(p)),2):
        if support[i]&support[j]:p[get(i)]=get(j)
    return tuple(tuple(i for i in range(len(p)) if get(i)==j) for j in range(len(p)) if get(j)==j)
def prod(xs):
    y=F(1)
    for x in xs:y*=x
    return y
n=0; merges=0
for masks in product(range(1,8),repeat=4):
  d0=[{j for j in range(3) if m>>j&1} for m in masks]
  for hull in ({0,1},{1,2},{0,1,2}):
    d=[d0[0]|hull]+d0[1:]
    c0=components(d0);c=components(d)
    if c!=c0:merges+=1
    assert all(any(set(block)<=set(new) for new in c) for block in c0)
    for vals in product((F(0),F(-2,3),F(5,7)),repeat=4):
        assert prod(vals)==prod(prod(vals[i] for i in block) for block in c)
        n+=1
assert merges>0
print(f'exact original key scalar grouping {n}; incomplete partitions merged {merges}')
