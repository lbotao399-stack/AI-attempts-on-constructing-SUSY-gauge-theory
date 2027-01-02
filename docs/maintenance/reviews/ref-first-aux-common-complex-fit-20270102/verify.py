from fractions import Fraction as Q
from itertools import product
from math import log
# Regular coefficient partition parity test with independent heat and mass parameters.
count=0
for a,b,c,d in product(range(-2,3),repeat=4):
    H=Q(1,100);v=Q(1,30)
    N=lambda h,m:a+b*m*m+c*h*m+d*h*h
    M=lambda h,m:a*h+b*m+c*h*h*m+d*m*m*m
    assert N(-H,-v)==N(H,v)
    assert M(-H,-v)==-M(H,v)
    assert N(H,v)-N(H,0)==b*v*v+c*H*v
    count+=1
# Log comparison: e^((2-c)b) cannot fit subpower S² at large y.
for logy in [100,1000,10000]:
    b=logy**2
    logS2=2*log(logy)**2
    assert b/2>logS2 and logS2>log(b)
    count+=1
print(f'PASS {count} exact parity and broad-disk scale diagnostics')
