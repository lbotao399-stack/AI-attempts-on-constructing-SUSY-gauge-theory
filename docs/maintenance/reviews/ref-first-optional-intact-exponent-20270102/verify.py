from fractions import Fraction as F
from itertools import product
checks=0
# The exact algebraic no-division re-entry requires equality only
# on nonzero intact default. Use rational symbolic exp-factor values.
for D0, D1 in product([F(0),F(1,2),F(1)],repeat=2):
    D=D0*D1
    for raw in product(range(-2,3),repeat=3):
        for new0 in range(-2,3):
            new=raw if D else (new0,raw[1]+1,raw[2]-1)
            R=F(1); N=F(1)
            for a,b in zip(raw,new):
                R*=a; N*=b
            assert D*R==D*N
            # Exact expanded protected Mayer, never raw exponent
            h=[a-1 for a in new]
            expansion=sum(F(1) if not any(flags) else __import__('math').prod(v for v,f in zip(h,flags) if f)
                          for flags in product([False,True],repeat=3))
            assert expansion==N
            checks+=1
# norm difference with physical chord sign: .5*(r^2-sine^2)=r^4/8
for r2 in [F(i,20) for i in range(81)]:
    sine2=r2-r2*r2/4
    assert sine2>=0
    assert (r2-sine2)/2==r2*r2/8
    checks+=1
print('PASS',checks,'exact intact-product/Mayer and chord correction diagnostics')
