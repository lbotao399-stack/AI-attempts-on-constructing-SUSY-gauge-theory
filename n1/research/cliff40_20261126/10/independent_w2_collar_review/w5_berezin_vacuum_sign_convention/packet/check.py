from fractions import Fraction as F
from math import prod
for V in range(1,6):
    # Each pair contributes L in the transformed exact top coefficient.
    for L in [F(2),F(3),F(5,2)]:
        pairs=6*V
        factors=[F((-1)**i*(i+2),i+1) for i in range(pairs)]
        orig=prod(factors)
        mapped=prod([L*v for v in factors])
        assert mapped/orig==L**pairs
        assert mapped*L**(-pairs)==orig
        assert mapped*L**pairs!=orig
for V in [1,2]:
    for N in range(5):
        exp=-6*V*(81**N-1)//80
        assert exp==-sum(6*V*81**k for k in range(N))
        if N<=3:
            assert prod(F(3)**(-6*V*81**k) for k in range(N))==F(3)**exp
print("PASS 15 exact Berezin top-coefficient controls and 10 staircase exponent checks")
