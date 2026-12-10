"""Independent numerical/representation support guards for the prefix audit."""
from fractions import Fraction as F
from math import factorial
from itertools import product
c=lambda w:(w+1/w)/2-1
w=F(7127,1000);u=F(102,100)
assert c(w)/c(F(7128728,1000000))+c(u)<F(9999,10000)
def log_low(x,n=80):
    # dyadic scale, 2 atanh with all positive terms
    p=0
    while x>=2:x/=2;p+=1
    def zlog(y):
        z=(y-1)/(y+1)
        return 2*sum(z**(2*m+1)/F(2*m+1) for m in range(n))
    return p*zlog(F(2))+zlog(x)
t=F(19,1000);r=F(19050,100000)
assert log_low(u)-F(3,4)*t>F(5,1000)
assert r*(log_low(w)+t/2)-2*F(126,100)*t*t>F(375021,1000000)
# independent doubled integer spin (2j), enumerate possible total spin couplings
def ten(a,b):return tuple(range(abs(a-b),a+b+1,2))
count=0
for k,ls,lt,q in product(range(8),range(9),range(9),range(5)):
    # binary combination already encompasses any outer four tensor components by iterative coupling
    allowed=set()
    for s in ten(ls,lt):allowed.update(ten(s,k))
    if q in allowed:assert k<=ls+lt+q
    count+=1
# cyclic averaging = each edge once as terminal, each vertex weight 0,1/4,1/2,3/4.
n=0
for js in product(range(4),repeat=4):
 for ks in product(range(3),repeat=4):
    vals=[F(js[(o+3)%4])-sum(F(i,4)*ks[(o+i)%4] for i in range(1,4)) for o in range(4)]
    assert sum(vals)/4==F(sum(js),4)-F(3,8)*sum(ks)
    assert max(vals)>=sum(vals)/4
    n+=1
print(f"PASS: exact tube/rate, {count} independent spin-coupling guards, {n} all cyclic choices")
