"""Independent finite fixtures for the analytic review, not a Wilson-law simulation."""
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import comb, factorial

weights = [(-1)**j * comb(4, j) for j in range(5)]
ntest = 0
for d, u, v, w, n in product(range(1, 10), range(-2, 3), range(-1,2), range(-1,2), (0, 3)):
    for i in range(4):
        for j in range(4-i):
            for k in range(4-i-j):
                for ell in range(4-i-j-k):
                    moment = sum(a*(u+h*d)**i*v**j*w**k*n**ell for h,a in enumerate(weights))
                    assert moment == 0
                    ntest += 1
    assert sum(a*(u+h*d)**4 for h,a in enumerate(weights)) == 24*d**4

# Full conditional product law with nonidentical chart distributions and a
# common latent variable. Center each chart by its conditional, not global, mean.
def law(y, i):
    a = F(1+(2*y+i) % 4, 7)
    vals = (-1+i-y, 3+i+2*y)
    mean = a*vals[0]+(1-a)*vals[1]
    return [(vals[0]-mean,a), (vals[1]-mean,1-a)]

def comp(n,m):
    if m==1:
        yield (n,)
        return
    for i in range(n+1):
        for t in comp(n-i,m-1):
            yield (i,*t)

counters = 0
for M,k in product(range(1,7), range(1,5)):
    ann_direct, ann_expand = F(0), F(0)
    for y,py in [(0,F(1,4)),(1,F(3,4))]:
        laws = [law(y,i) for i in range(M)]
        full = sum((sum(z for z,_ in q)/M)**(2*k)*reduce(
            lambda x,t:x*t[1], q, F(1)) for q in product(*laws))
        moment_separate = F(0)
        ntuples = 0
        for a in comp(2*k,M):
            mult = factorial(2*k)
            term = F(1)
            for i, j in enumerate(a):
                mult //= factorial(j)
                term *= sum(p*z**j for z,p in laws[i])
            if 1 in a:
                assert term == 0
            else:
                assert sum(j>0 for j in a) <= k
                ntuples += mult
            moment_separate += mult*term
        assert ntuples <= (2*k)**(2*k)*M**k
        assert full == moment_separate / M**(2*k)
        ann_direct += py*full
        ann_expand += py*moment_separate / M**(2*k)
    assert ann_direct == ann_expand
    counters += 1

# Exact exponents, using dyadic powers without computing any floating rate.
rates = 0
for b, r, m in product(range(16,101,4), range(0,13), range(0,110,9)):
    delta = F(b,2)-4*r
    if delta <= 0:
        continue
    max_j = min(F(2,5)*delta, F(m,6))
    j = max_j.numerator // max_j.denominator
    assert F(5,2)*j <= delta and 3*j <= F(m,2)
    assert F(5,2)*(j+1) > delta or 3*(j+1) > F(m,2)
    rates += 1
for n in range(1,40):
    eta = F(n, 320)
    width = F(1,8)-eta
    assert F(2,5)*(F(1,2)-4*width) == F(8,5)*eta < 1
print(f"PASS: {ntest} exact ambient finite-difference moments, {counters} dependent-exterior/"
      f"conditionally independent moment fixtures, {rates} dyadic threshold guards, 39 physical-rate guards.")
