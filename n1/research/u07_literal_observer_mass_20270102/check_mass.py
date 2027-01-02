"""Rational exact replay of finite positive overlap height polynomial identity."""
from fractions import Fraction as Q
from itertools import product


def add(p, q):
    n = max(len(p), len(q))
    return tuple((p[i] if i < len(p) else Q(0)) +
                 (q[i] if i < len(q) else Q(0)) for i in range(n))


def mul(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return tuple(out)


def power(p, n):
    ans = (Q(1),)
    for _ in range(n):
        ans = mul(ans, p)
    return ans


def scale(x, p):
    return tuple(x*a for a in p)


def shift(p, n):
    assert n >= 0
    return (Q(0),)*n + p


def evaluate(p, m):
    return sum(a*m**i for i, a in enumerate(p))


def base(spectra, except_index=None):
    ans = (Q(1),)
    for i, (u, r, _) in enumerate(spectra):
        ans = mul(ans, power((u, Q(0), 1-u), r-(i == except_index)))
    return ans


def paired(spectra, r0, a0):
    out = (Q(0),)
    if r0:
        out = add(out, shift(scale(a0, base(spectra)), r0-1))
    else:
        assert a0 == 0
    for i, (u, _, ac) in enumerate(spectra):
        out = add(out, shift(scale(ac*(1-u), base(spectra, i)), r0+1))
    return out


checks = 0
third_checks = 0
for r0, r1, r2 in product((0, 2, 4, 6), (1, 2, 3), (1, 2, 3)):
    for a0 in ((Q(0),) if r0 == 0 else (Q(0), Q(1,5), Q(2,5))):
        spectra = ((Q(1,7), r1, Q(1,5)), (Q(5,7), r2, Q(2,5)))
        poly = paired(spectra, r0, a0)
        assert all(a >= 0 and (i%2 or a == 0) for i,a in enumerate(poly))
        p0 = evaluate(base(spectra), Q(0))
        expected = (p0*sum(a*(1-u)/u for u,_,a in spectra) if r0 == 0 else
                    a0*p0 if r0 == 2 else Q(0))
        assert poly[1] == expected
        S1 = sum(r*(1-u)/u for u,r,_ in spectra)
        Q1 = sum(a*(1-u)/u for u,_,a in spectra)
        Q2 = sum(a*((1-u)/u)**2 for u,_,a in spectra)
        expected3 = p0*(S1*Q1-Q2 if r0==0 else a0*S1+Q1 if r0==2 else a0 if r0==4 else 0)
        assert poly[3] == expected3
        p2 = shift(base(spectra), r0)
        assert p2[2] == p0*(S1 if r0==0 else 1 if r0==2 else 0)
        third_checks += 1
        for m in (Q(1,13), Q(1,5), Q(1,2), Q(9,10)):
            p_m = m**r0*evaluate(base(spectra), m)
            inverse = a0/m**2+sum(a*(1-u)/(u+(1-u)*m*m) for u,_,a in spectra)
            assert evaluate(poly,m) == p_m*m*inverse
            checks += 1
print(f"PASS: {checks} exact rational polynomial/inverse and nullity cases; {third_checks} exact degree-three and vacuum-degree-two coefficients")
