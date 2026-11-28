from fractions import Fraction as F
from itertools import product
a=F(1,4)
def noise(v,p): return (1 if v==p else a)/(1+a)
# At fixed negative output, the center transfer has negative odd eigenvalue.
v=-1
assert noise(v,1)-noise(v,-1)==F(-3,5)
n=0
for x,y in product((-1,1),repeat=2):
    # Tags select p=±xy. Both tag probabilities depend on the fine pair.
    q=F(2+x+y+2,8)
    weights=(q,1-q)
    p=(x*y,-x*y)
    assert sum(weights[i]*noise(v,p[i]) for i,v in product(range(2),(-1,1)))==1
    n+=1
print(f'fixed negative-output odd eigenvalue = -3/5; normalized removed factors = 1 on {n} fine states')
