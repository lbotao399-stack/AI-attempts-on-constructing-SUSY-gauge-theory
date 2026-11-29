from fractions import Fraction as F
from math import factorial,prod
from itertools import product
from functools import lru_cache

@lru_cache(None)
def moment(a):
    if any(k%2 for k in a): return F(0)
    return F(prod(prod(range(1,k,2)) for k in a),prod(range(4,4+sum(a),2)))

def unit(i):return tuple(int(i==j) for j in range(4))
def add(*p):return tuple(map(sum,zip(*p)))
z=(0,)*4
assert moment(z)==1 and sum(moment(add(unit(i),unit(i))) for i in range(4))==1
s=F(3,4)
lhs=sum(s**k/F(factorial(k))*moment((k,0,0,0)) for k in range(17))
rhs=sum((s*s/4)**k/F(factorial(k)*factorial(k+1)) for k in range(9))
assert lhs==rhs
assert sum(moment((k,0,0,0)) for k in (1,3,5))==0

# Fixed polynomial control with both odd and even q-modes.
# Ambient F is even; Wilson's exponential supplies the linear component.
P={z:F(1),add(unit(0),unit(0)):F(1,2)}
for k in range(7):
    for a,c in tuple(P.items()) if k==0 else ():
        assert len(a)==4 and c
base=dict(P)
b={}
for a,c in base.items():
    for k in range(9):
        t=add(a,(k,0,0,0))
        b[t]=b.get(t,F(0))+c*s**k/factorial(k)
I=lambda a:sum(c*moment(add(a,k)) for k,c in b.items())
linear=sum(I(unit(i))**2 for i in range(4))
quadratic=sum((I(add(unit(i),unit(j)))-F(int(i==j),4)*I(z))**2 for i,j in product(range(4),repeat=2))
expected=F(2,3)*linear+12*quadratic
actual=F(2,3)*sum(I(unit(i))*I(unit(i)) for i in range(4)) + 12*sum(I(add(unit(i),unit(j)))**2 for i,j in product(range(4),repeat=2))-3*I(z)**2
assert actual==expected and expected>0
tail=F(3)*sum(map(abs,base.values()))*s**9/factorial(9)
assert tail<F(1,10**5)
print(f'axis series exact (degree 16); shared-exterior two-copy exact=true; degree 8 tail <1e-5 ({float(tail):.3g})')
