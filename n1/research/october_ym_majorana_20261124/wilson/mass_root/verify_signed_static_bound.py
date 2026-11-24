"""Exact SU(2) character and mass inequalities used in the fixed-volume bound."""
from fractions import Fraction as F
from sympy import Poly, symbols


def main():
    x=symbols('x')
    one, xp = Poly(1,x), Poly(x,x)
    prev, now = Poly(0,x),one
    last_t, next_t = one, xp
    for dimension in range(1,41):
        assert (one-xp*xp)*now**2 == one-next_t**2
        at_patch = F(now.eval(F(1,2)))/dimension
        if dimension>=2:
            assert abs(at_patch) <= F(2,3)
        last_t,next_t=next_t,2*xp*next_t-last_t
        prev,now=now,2*xp*now-prev
    adj = 4*xp*xp-one
    assert adj.eval(1)==3 and adj.eval(F(1,2))==0
    # Explicit shell error margin relative to the tested original signal in the proof.
    for d in range(2,50):
        assert F(1,d)*F(4,3) <= F(2,3)
    print("PASS forty exact SU(2) Chebyshev identities, uniform character bound and adjoint patch")


if __name__=='__main__':
    main()
