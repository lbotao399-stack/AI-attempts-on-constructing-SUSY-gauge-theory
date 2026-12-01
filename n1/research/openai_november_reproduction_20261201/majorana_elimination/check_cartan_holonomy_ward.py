"""Exact checks of the charge projection, Ward clocks, and center error constants."""
from fractions import Fraction as Q
from itertools import product
import sympy as sp


def rotation(cosine, sine):
    return sp.Matrix([[cosine, -sine, 0], [sine, cosine, 0], [0, 0, 1]])


def shift_norms():
    pulse = rotation(sp.Rational(4, 5), sp.Rational(3, 5))
    for n, twist in product((3, 4, 5), (sp.eye(3), pulse, pulse.T, pulse**2)):
        shift = sp.zeros(n)
        for i in range(n):
            shift[i, (i + 1) % n] = 1
        difference = sp.kronecker_product(shift, twist * (pulse - pulse.T))
        skew = difference - difference.T
        assert (skew.T * skew).trace() == 16 * n * sp.Rational(3, 5)**2
        action = sp.kronecker_product(sp.eye(n), pulse)
        assert skew * action == action * skew


def spin_density(a, cosine, sine):
    # Occupations: vacuum, two holes filled, one positive or one negative charge.
    b = a + 1 - cosine
    shear = sp.eye(4)
    shear[0, 1] = sine
    return shear * sp.diag(b**2, 1, b, b) * shear.T


def projected_trace():
    pulse = rotation(sp.Rational(4, 5), sp.Rational(3, 5))
    charges = (0, 0, 1, -1)
    projector = sp.diag(*(int(i + j == 0) for i, j in product(charges, repeat=2)))
    # The two spin copies can use opposite, fixed occupation phases.
    for n, mass, twist in product((36, 39), (-1, 0, 1), (sp.eye(3), pulse)):
        a = 1 + sp.Rational(mass, 2592)
        j, l = n // 3 - 4, n - n // 3 + 2

        def density(angle):
            return spin_density(a, angle[0, 0], angle[1, 0])

        flat = density(twist)
        plus, minus = density(twist * pulse), density(twist * pulse.T)
        fj, fl = (sp.kronecker_product(flat**power, flat**power) for power in (j, l))
        fp, fm = (sp.kronecker_product(f, f) for f in (plus, minus))
        readings = [(projector * f * fj * g * fl).trace()
                    for f, g in product((fp, fm), repeat=2)]
        difference = fp - fm
        assert difference * projector == projector * difference
        contrast = readings[0] - readings[1] - readings[2] + readings[3]
        assert contrast == (projector * difference * fj * difference * fl).trace() > 0
        if twist == sp.eye(3):
            b, v = a + 1 - pulse[0, 0], pulse[1, 0]
            common = a**(2*(j+l))*(b*b+v*v)**2 + 1 + 2*a**(j+l)*b*b
            odd = v*v*(a**(2*j) + a**(2*l))
            assert (fp * fj * fp * fl).trace() == (common + odd)**2
            assert (fp * fj * fm * fl).trace() == (common - odd)**2


def ward_clocks():
    for n in range(36, 154, 3):
        t = n // 3
        support = {0, 1, 2, t-3, t-2, t-1}
        for lag, sources in ((t-1, {0}), (t, set()), (t+1, set())):
            assert {s for s in support if (s+lag) % n in support} == sources
        for a in (Q(2591,2592), Q(1), Q(2593,2592)):
            def images(u):
                return a**(n-u-1)/(1+a**n), -a**(u-1)/(1+a**n)
            g, h = images(t)
            x, y = images(t-1)
            c = (2*(g+h), 2*(g-h))
            tau = ((y-x)/n, (x+y)/n)
            s = tuple((right-left)/2 for right, left in zip(
                (2*(images(t+1)[0]-images(t+1)[1]), 2*sum(images(t+1))),
                (2*(x-y), 2*(x+y))))
            d = c[0]*tau[1]-c[1]*tau[0]
            p = s[1]*tau[0]-s[0]*tau[1]
            assert d == 4*(g*x+h*y)/n > 0 and p == (a-1/a)*d/2
            assert d >= min(a,1/a)**(2*t-1)/(a*a*n)


def center_constants():
    # A base plaquette has four incident cubes and disjoint sets of other faces.
    from itertools import combinations
    face = ((0,0,0,0), (0,1))
    adjacent = []
    for axis, side in product((2,3), (0,1)):
        base = list(face[0])
        base[axis] -= side
        faces = set()
        for i, j in combinations((0,1,axis), 2):
            k = next(k for k in (0,1,axis) if k not in (i,j))
            for offset in (0,1):
                origin = list(base)
                origin[k] += offset
                faces.add((tuple(origin), (i,j)))
        assert face in faces
        adjacent.append(faces - {face})
    assert len(set.union(*adjacent)) == 20
    x = Q(6,36**3)
    assert Q(6**6,720)/(1-x) <= 66
    p = Q(66,36**21)
    assert 129/(1-256*p) < 130
    assert (2*(258+128+Q(258,1000))+130*258)/(1-256*p) < 40000
    assert 40000 * 36 * p < Q(1,8)


if __name__ == "__main__":
    shift_norms()
    projected_trace()
    ward_clocks()
    center_constants()
    print("12 twisted shift norms, 12 projected Fock contrasts, 120 rational Ward masses,")
    print("120 support tests, four cube incidences, and center/derivative margins passed.")
