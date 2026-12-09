"""R96 finite exact tests. Gaussian integer pairs and Fractions; no Wilson law,
continuum Sobolev estimate, Gibbs expectation, or physical-scale conclusion
is inferred from these examples. Run: python3 -I -B verify_sobolev_band.py.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from random import Random


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def mul(k, x):
    return tuple(k*a for a in x)


def sub(x, y):
    return add(x, mul(-1, y))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def spin(k, v):
    # Four Hermitian Clifford generators X I, Y I, Z X, Z Y.
    # Each site vector has 4 spin * 3 adjoint colors * 2 real quadratures.
    ans = [0]*24
    for j in range(4):
        a, b = divmod(j, 2)
        i = j ^ (2 if k < 2 else 1)
        phase = (1 if k < 2 or a == 0 else -1)
        for c in range(3):
            x, y = v[6*j+2*c:6*j+2*c+2]
            if k in (1, 3):
                phase_y = (1 if (a if k == 1 else b) == 0 else -1)
                x, y = -phase_y*y, phase_y*x
            ans[6*i+2*c:6*i+2*c+2] = phase*x, phase*y
    return tuple(ans)


def chir(v):
    return tuple(x*(-1 if j//6 in (1, 2) else 1) for j, x in enumerate(v))


def signed_rotations():
    els = []
    for p in permutations(range(3)):
        parity = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        for s in product((-1, 1), repeat=3):
            if parity*s[0]*s[1]*s[2] == 1:
                els.append((p, s))
    return els


def rotate(v, rot, seam, transpose=False):
    p, sign = rot
    ans = [0]*24
    for j, c, r in product(range(4), range(3), range(2)):
        i, h = (c, p[c]) if transpose else (p[c], c)
        ans[6*j+2*i+r] = seam*sign[c]*v[6*j+2*h+r]
    return tuple(ans)


def wilson_checks(n, seed):
    # Genuine finite Wilson stencil at m=-1/4; all four cuts antiperiodic.
    rng = Random(seed)
    sites = list(product(range(n), repeat=4))
    els = signed_rotations()
    U = {(z, k):rng.choice(els) for z in sites for k in range(4)}
    def hop(z, k, step, v):
        w = list(z)
        w[k] = (z[k]+step) % n
        w = tuple(w)
        seam = -1 if z[k]+step not in range(n) else 1
        return rotate(v[w], U[(z if step == 1 else w, k)], seam, step == -1)

    def apply(v):
        h, energy, edges = {}, 0, 0
        for z in sites:
            a, w2, k2 = v[z], (0,)*24, (0,)*24
            for k in range(4):
                f, b = hop(z, k, 1, v), hop(z, k, -1, v)
                w2 = add(w2, sub(mul(2, a), add(f, b)))
                k2 = add(k2, spin(k, sub(f, b)))
                e = sub(a, f)
                # Exact squared reverse triangle from Cauchy, no square roots:
                # norm diff squared <= distance squared iff dot(a,f)<=|a||f|.
                assert dot(a,f) <= 0 or dot(a,f)**2 <= dot(a,a)*dot(f,f)
                energy += dot(e,e)
                edges += 1
            h[z] = chir(add(mul(-1,a), mul(2,add(w2,k2))))
        norm2 = sum(dot(a,a) for a in v.values())
        form = sum(dot(v[z],chir(h[z])) for z in sites)
        assert form == -norm2 + 2*energy    # Re <v,4Dv>
        return h, edges
    def random_field():
        return {z:tuple(rng.randrange(-4,5) for _ in range(24)) for z in sites}
    u, v = random_field(), random_field()
    Hu, a = apply(u)
    Hv, b = apply(v)
    assert sum(dot(u[z],Hv[z]) for z in sites) == sum(dot(Hu[z],v[z]) for z in sites)
    # Check imaginary part as well: realification of multiplication by i.
    def itimes(x):
        return tuple(y for j in range(0,len(x),2) for y in (-x[j+1],x[j]))
    assert sum(dot(itimes(u[z]),Hv[z]) for z in sites) == sum(dot(itimes(Hu[z]),v[z]) for z in sites)
    for k in range(4):
        w = u[sites[0]]
        assert spin(k,spin(k,w)) == w
        assert chir(spin(k,w)) == mul(-1,spin(k,chir(w)))
        for j in range(k):
            assert spin(j,spin(k,w)) == mul(-1,spin(k,spin(j,w)))
    return a+b


def scaling_checks():
    count = 0
    for a in range(1, 18):
        for b in range(2*a, 3*a+1):
            p, t = Q(b,2*a), Q(b,a)
            g = 1/t
            near, far = (4-Q(4,3)*(2+g))*Q(3,4), (4-2*(2+g))/2
            assert near == 1-g > 0 and far == -g < 0
            assert Q(1,2)-near/2 == -far/2 == g/2
            x = 1/(2-g)
            assert x == 1-x*(1-g)
            assert Q(3,5) <= x <= Q(2,3)
            assert p != 1 or x == Q(2,3)
            assert p != Q(3,2) or x == Q(3,5)
            count += 1
    for i in range(7, 130):
        d = 1/Q(i)
        w = (Q(1,6)-d)/(Q(1,3)-d)
        assert w*Q(2,3)+(1-w)*(Q(1,3)+d) == Q(1,2)
        assert 2*(w*Q(3,5)+(1-w)/2) == Q(11,10)-d/(10*(Q(1,3)-d))
        assert Q(11,10) - (1-Q(2,3)) == Q(23,30)
        assert Q(1,3) - 4*(Q(1,12)+d) == -4*d
        count += 1
    return count


def band_sum_checks():
    # Exact geometric high-band split for t=2, 5/2, 3 by choosing β and S
    # as powers of two with lattice spectral ratio 2^l to clear radicals.
    # This tests finite sums, not continuum transfer spectrum.
    count = 0
    for t in (Q(2),Q(5,2),Q(3)):
        g, x = 1/t, 1/(2-1/t)
        l = g.denominator
        for n in range(1,10):
            S = Q(2)**(-l*n*x.numerator)
            beta = Q(2)**(l*n*x.denominator)
            hi = Q(0)
            for j in range(0,n*x.numerator+1):
                high_pow = (l*j-l*n*x.numerator)*(g-1)
                assert high_pow.denominator == 1
                hi += Q(2)**int(high_pow)/beta
            assert S == Q(2)**int(l*n*x.numerator*(1-g))/beta
            ratio = Q(2)**int(l*(g-1))
            assert hi <= S/(1-ratio)
            lo = sum((S/Q(2)**(l*j) for j in range(1,n+3)), Q(0))
            assert lo <= S
            count += 1
    return count


if __name__ == '__main__':
    instances = [(n,seed) for n in (2,3) for seed in (7303,9601,9602)]
    edges = sum(wilson_checks(n,seed) for n,seed in instances)
    print(f'{len(instances)} exact 4D all-AP Wilson real/imaginary hermiticity and kinetic forms; '
          f'{edges} signed-transport edge checks; {scaling_checks()} rational scaling/interpolation cases; '
          f'{band_sum_checks()} exact full finite geometric splits: PASS')
