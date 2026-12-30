"""Exact arithmetic checks for the weighted recursion. No gauge-law input."""
from fractions import Fraction as F
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")

rng = Random(1655)
charges = transitions = sums = scales = 0
for o, e, f in product(range(12), repeat=3):
    b = o + 2*(e+f)
    if b and (o+2*e-2*f) % 4 == 0:
        assert b >= 4 and b % 4 == 0
        charges += 1
for E in range(1, 9):
    for N in range(1, 13):
        s = [rng.randrange(E+1)]
        x = E - s[0]
        for j in range(N-1):
            D = rng.randint(2*E, 8*E)
            A = rng.randint(0,D//2)
            P = rng.randint(0,D//(2*E))
            y = (A*x + P*x*x)//D
            assert 2*P*x <= D and y <= x
            s.append(rng.randint(0,y))
            x = y - s[-1]
            assert x+sum(s) <= E
            transitions += 1
        for u,v in [(0,1),(1,3),(2,3),(37,38)]:
            paid = 0
            for r,c in enumerate(s,1):
                paid = paid*v + c*u**r
            ratio = F(u,v)
            direct = sum(c*ratio**r for r,c in enumerate(s,1))
            assert F(paid,v**N) == direct
            assert direct+x*ratio <= E*ratio
            assert (v-u)*paid + E*u**(N+1) <= E*u*v**N
            saturated = sum(E*ratio**r for r in range(1,N+1))
            assert (1-ratio)*saturated + E*ratio**(N+1) == E*ratio
            sums += 1
for k in range(1, 16):
    L = 3**k
    v = 3**(8*k//5)
    assert 1 < v and v**5 <= L**8 < (3*v)**5
    assert (v**5 == L**8) == (k%5 == 0)
    for N in range(1, 9):
        a = F(1,2*L**N)
        for r in range(1,N+1):
            rho5 = F(1,a**5*L**(3*r))
            assert rho5 == 2**5*L**(5*N-3*r) >= 2**5*L**(2*N)
            assert F(1,L**(20*r)*rho5**4) == a**20/L**(8*r)
            for b in (4,8,12,20):
                assert F(1,L**(20*r)*rho5**b) <= (a**4/v**r)**5
                scales += 1
# Separate estimates need not bound the total. At E=8, D=16, A=8, P=1,
# each output can be 8 at each transition while the joint condition fails.
assert 16*8 == 8*8 + 8**2 < 16*(8+8)
print("Neutral charges",charges,"adaptive transitions",transitions,
      "rational sums",sums,"triadic scale/degree checks",scales)
