"""Exact finite CAR check of the cubic AP mode expansion (two momenta)."""
from fractions import Fraction as F
from itertools import product

def apply_gamma(state, j):
    return state ^ (1 << j), (-1)**((state & ((1 << j)-1)).bit_count())

def cubic(state, jp):
    coeff = 1  # common i cancels in squared matrix entries
    for c in reversed(range(3)):
        state, s = apply_gamma(state, 2*c+jp[c])
        coeff *= s
    return state, coeff

ncheck = 0
# A real normalized zero- or pi-momentum Fourier smear over two sites.
for shift, lamb, N in product(range(2), [(F(1),F(1,3)),(F(1,2),F(1,3))], (2,4,6)):
    def lam(state):
        out = F(1)
        for j in range(6):
            if state >> j & 1:
                out *= lamb[j%2]
        return out
    Z = sum(lam(state)**N for state in range(64))
    assert Z == ((1+lamb[0]**N)*(1+lamb[1]**N))**3
    ncheck += 1
    arrows = [(jp, F(1,4)) for jp in product(range(2),repeat=3) if sum(jp)%2==shift]
    for state in range(64):
        assert len({cubic(state,jp)[0] for jp,_ in arrows}) == 4
        assert sum(w for _,w in arrows) == 1
        ncheck += 1
    for u in range(N+1):
        direct = F(0)
        mode = F(0)
        for state in range(64):
            for jp, w in arrows:
                output, sign = cubic(state,jp)
                direct += lam(state)**(N-u)*lam(output)**u*w*sign**2/Z
        for jp,w in arrows:
            for sig in product((1,-1),repeat=3):
                contribution = w
                for p,s in zip(jp,sig):
                    contribution *= lamb[p]**(u if s==1 else N-u)/(1+lamb[p]**N)
                mode += contribution
        assert direct == mode
        ncheck += 1
print(f'{ncheck} exact cubic CAR, AP normalization and both-arc mode-sum checks')
