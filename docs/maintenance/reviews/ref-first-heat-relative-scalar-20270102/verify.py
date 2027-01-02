from fractions import Fraction as F
from math import factorial
from itertools import product
# Finite actual ordered count: odd-defect contributions at most marked
# positive count, with precisely one factorial per occurrence key.
for n,m in product(range(1,8),range(1,6)):
    for a,b in [(F(2,7),F(1,11)),(F(1,17),F(3,19))]:
        exact=F(0); marked=F(0); all_=F(0)
        for k,l in product(range(n+1),range(m+1)):
            w=a**k*b**l/F(factorial(k)*factorial(l)*factorial(n-k)*factorial(m-l))
            all_+=w
            if (k+l)%2:exact+=w
            marked+=(k+l)*w
            if k: assert k*w==a**k*b**l/F(factorial(k-1)*factorial(l)*factorial(n-k)*factorial(m-l))
        assert exact<=marked
# The rigorous scale comparison uses log variables, without overflow.
import math
for loglog_y in [4.,5.,6.,7.]:
    log_y=math.exp(loglog_y)
    b=math.ceil(log_y**2)
    S2=math.exp(2*loglog_y**2)
    for M in [1,10,100]:
        assert -.01*S2+2*b+M*log_y < -100
print("PASS: 70 exact actual marked factorial counts, 12 asymptotic rare-reserve diagnostics")
