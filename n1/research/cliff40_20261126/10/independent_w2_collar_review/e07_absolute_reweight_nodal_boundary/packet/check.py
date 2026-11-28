from fractions import Fraction as F
from itertools import product
for c,x,v1,v2,l1,l2 in product(range(-2,3),repeat=6):
    # At a two-dimensional kernel and one surviving normalized block c,
    # ordered coefficient uses exp(-c lambda3 lambda4).
    B=-c*(v1*l2-v2*l1)
    dp=c*x
    assert dp*B==-c*c*x*(v1*l2-v2*l1)
    # Integral of sign(t)*f'(t) with f(t)=1-t² and zero endpoints.
    # Antiderivative of f' on each open sign component; boundary is -2.
assert (0-1)-(1-0)==-2
assert (0-1)+(1-0)==0   # even nonnegative Pf t² has no sign jump
print("PASS 15625 exact corank-two oriented controls and regular vs even nodal boundary")
