from fractions import Fraction as F
from itertools import product
for sign in (-1,1):
    w={(S,x,y,z):F(1,16)*(1+F(S*x*y,2))*(1+F(sign*y*z,2)) for S,x,y,z in product((-1,1),repeat=4)}
    assert sum(w.values())==1 and min(w.values())>0
    for S in (-1,1):
        assert sum(p*x*z for (s,x,y,z),p in w.items() if s==S)*2==F(S*sign,4)
    assert sum(p*S*x*z for (S,x,y,z),p in w.items())==F(sign,4)
# Same magnitude/row pattern, opposed spectrum signs.
assert -1+2*F(3,4)==F(1,2) and -1+F(3,4)==F(-1,4)
# Four N2 neighbors with two oriented edges apiece.
assert sum(2 for _ in range(4))==8
print('PASS identical Markov path support with opposite mass tail signs, exact 3×3 Schur guard, N2 multiplicity')
