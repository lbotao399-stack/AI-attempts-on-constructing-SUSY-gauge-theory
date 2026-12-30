"""Exact rational certificate for the corrected action-exponent margin."""
from fractions import Fraction as F
from math import factorial
# e = sum_{k>=0} 1/k!. Bound remainder after n using geometric ratio <=1/(n+2).
n=7
lo=sum((F(1,factorial(k)) for k in range(n+1)),F(0))
hi=lo+F(1,factorial(n+1))/(1-F(1,n+2))
assert hi<F(45,16)
# Bare beta slope 3/pi^2, action lower 2*pi^2/e, tilt 15/16.
raw=F(6,1)/hi
tilted=F(15,16)*raw
assert raw>2 and tilted>2
# 15/16*3*(32/45)=2, i.e. required strict energy > (32/45)*pi^2.
assert F(15,16)*3*F(32,45)==2
print("PASS: rational e upper bound establishes raw and tilted strict exponent >2; corrected threshold 32*pi^2/45.")
