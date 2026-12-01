from fractions import Fraction as F
from math import exp, factorial, log, sinh, sqrt
for n in range(1,129):
    assert factorial(2*n+1) >= 6**n * factorial(n)
pairs = 0
for a in range(33):
    A=F(a,7)
    for b in range(33):
        B=F(b,9)
        xstar = -1 if A>=2*B else -A/(2*B)
        upper = A if A>=2*B else B+A*A/(4*B)
        assert -A*xstar+B*(1-xstar*xstar)==upper
        assert all(-A*x+B*(1-x*x)<=upper for x in (F(j,16) for j in range(-16,17)))
        pairs += 1
for t in (0,0.01,0.2,1,2,4):
    f=1 if t==0 else sinh(t)/t
    h=2/4096
    trap=h*((exp(-t)+exp(t))/2+sum(exp(t*(-1+h*j)) for j in range(1,4096))) /2
    assert abs(f-trap) <= max(1,f)*4e-7
print(f'PASS: 128 factorial terms, {pairs} exact rational vertex cases, 6 orientation-integral controls; no native face evaluated')
