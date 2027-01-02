from fractions import Fraction as Q
from itertools import product
from math import factorial
# Signed cancellation does not bound subset, positive sum does.
assert abs(sum([1,-1]))==0 and abs(sum([1]))==1
count=0
# Every assignment has one canonical output or zero. Preserve positional labels.
for coeff in product(range(-2,3), repeat=4):
    out=[0,1,0,2]
    for keep in product([False,True],repeat=4):
        c=[sum(coeff[i] for i in range(4) if keep[i] and out[i]==k) for k in range(3)]
        assert sum(map(abs,c))<=sum(abs(coeff[i]) for i in range(4) if keep[i])<=sum(map(abs,coeff))
        count+=1
# Positive original source product, same one divided exponent coefficient.
for m in range(6):
    aa=[Q(1,3),Q(-1,4),Q(1,5)]
    full=sum(abs(__import__('functools').reduce(lambda x,y:x*y,t,Q(1))) for t in product(aa,repeat=m))/factorial(m)
    assert full==sum(map(abs,aa))**m/factorial(m)
    # signed subset is bounded by the same original positive price
    subset=sum(__import__('functools').reduce(lambda x,y:x*y,t,Q(1)) for i,t in enumerate(product(aa,repeat=m)) if i%2==0)/factorial(m)
    assert abs(subset)<=full
    count+=1
print(f'PASS {count} exact restricted positive-assignment/one-divisor checks')
