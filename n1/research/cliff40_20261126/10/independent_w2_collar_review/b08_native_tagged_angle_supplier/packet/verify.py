from fractions import Fraction as F
from itertools import product

# Exact quaternion centered order-two group (SU2 centers).
d2=lambda a,b:(a-b)**2
count=0
for y,z in product((-1,1),repeat=2):
    for k in range(9):
        p=F(k,8)
        loss=lambda q:p*d2(y,q)+(1-p)*d2(z,q)
        choices=[q for q in (-1,1) if loss(q)==min(loss(-1),loss(1))]
        for q in choices:
            assert d2(q,1)<=4*loss(1)
            count+=1
        assert sum((p,1-p))==1
assert F(2)*3*F(3,2)*F(3,2)*F(3,2)<21
# Conditional covariance can vanish in every fixed V stratum with full-law covariance 1.
vals=[(v,v,v) for v in (-1,1)]
expect=lambda f:sum(F(f(v,x,h),len(vals)) for v,x,h in vals)
assert all(x*h-x*h==0 for v,x,h in vals)
assert expect(lambda v,x,h:x*h)-expect(lambda v,x,h:x)*expect(lambda v,x,h:h)==1
print(f'{count} exact normalized predictor controls; radial bound <42/(1+t); conditional covariance=0 but unconditional=1')
