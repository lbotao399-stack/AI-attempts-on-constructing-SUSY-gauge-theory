from fractions import Fraction as F
from itertools import product
theta=F(1,10**17)
assert F(16)*theta<F(8,5) and F(8)*theta<2
q=(F(3,5),F(4,5)); r=(F(0),F(1))
assert q[0]*r[0]-q[1]*r[1]==F(-4,5)
for n in (6,8):
    sigs=list(product((1,-1),repeat=n))
    assert len({(s[0],tuple(s[t]*s[(t+1)%n] for t in range(n))) for s in sigs})==2**n
rad=theta/4
assert 8*rad**3/(3*4**3)>F(1,10**55)
print("PASS native two-loop class labels and strict interval/ball bounds")
