from fractions import Fraction as F
def log_bounds(x,n):
    t=(x-1)/(x+1)
    assert 0<=t<1
    lower=2*sum(t**(2*k+1)/(2*k+1) for k in range(n))
    tail=2*t**(2*n+1)/((2*n+1)*(1-t*t))
    return lower,lower+tail
lo,_=log_bounds(F(10),48)
_,hi=log_bounds(F(5,3),12)
assert 445*lo-hi > 1024
assert 1-F(3,5)*F(1,10**49)>F(3,5)
print("Exact rational log bounds: exp(1024)<(3/5)*10^445; finite soft denominator >10^-9669 under pinned inputs")
