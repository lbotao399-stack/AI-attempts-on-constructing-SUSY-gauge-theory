from fractions import Fraction as F
from random import Random
r=Random(283)
for _ in range(300):
    # Ice wear exact algebra with arbitrary scalar, protected and compensating terms;
    # actual base could have zero mints, never invert.
    good,scalar,comp,bad=[F(r.randrange(-20,20),7) for j in range(4)]
    E=good-scalar-comp
    base=F(r.randrange(0,7),5)
    eps=F(r.randrange(1,7),19)
    derivative=eps*scalar*base+eps*E*base+eps*(bad+comp)*base
    assert derivative==eps*(good+bad)*base
print("PASS 300 rational compensation/source product identities including zero base")
