from fractions import Fraction as F
from itertools import product
from math import prod

def moment(exps):
    num = prod(prod(range(1, 2 * k, 2)) for k in exps)
    den = prod(range(4, 4 + 2 * sum(exps), 2))
    return F(num, den)

assert moment([2,0,0,0]) == F(1,8)
assert moment([4,0,0,0]) == F(7,128)
assert moment([2,2,0,0]) == F(3,640)
assert 4*moment([4,0,0,0])+12*moment([2,2,0,0])-F(1,4)==F(1,40)
s=F(1,100)
assert -s/40+s*s/(2*(1-s)) < -s/80
count=0
for k in product(range(9), repeat=4):
    if not sum(k): continue
    u=[F(z,sum(k)) for z in k]
    direct=sum(x/(1-s+s*x) for x in u)
    rem=sum(x*s*s*(1-x)**2/(1-s+s*x) for x in u)
    assert direct == 1+s*(1-sum(x*x for x in u))+rem
    assert 0<=rem<=s*s/(1-s)
    count += 1
print(f'OK: sphere moments, rational signed gap, {count} exact angle fixtures')
