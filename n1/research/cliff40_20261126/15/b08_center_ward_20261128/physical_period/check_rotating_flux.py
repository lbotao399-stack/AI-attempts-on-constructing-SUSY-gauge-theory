"""Exact Clifford contractions and the three shifted electric clovers."""
import sympy as sp
from check_flux import B, minus, plus, space, time


def trace(sink, source, projection, g, f):
    return -sp.trace(projection * sink * (g * plus + f * minus) * source)


def run():
    g, f, a, b = sp.symbols("g f a b", nonzero=True, real=True)
    before, at, after = sp.symbols("h_minus h_zero h_plus", real=True)
    electric = [time * gamma for gamma in space]
    c, tau, supercurrent = [], [], []
    for projection in (sp.eye(4), time):
        for j in range(3):
            for k in range(3):
                for left in (electric[j], electric[j]*time, space[j]):
                    if j != k:
                        assert trace(left, electric[k], projection, g, f) == 0
            for left, right in ((B, electric[j]), (electric[j], B),
                                (B*time, electric[j]), (electric[j]*time, B), (space[j], B)):
                assert trace(left, right, projection, g, f) == 0
            for left in (electric[j], electric[j]*time, space[j]):
                ref = (electric[0] if left == electric[j] else
                       electric[0]*time if left == electric[j]*time else space[0])
                assert sp.expand(trace(left, electric[j], projection, g, f)
                                 - trace(ref, electric[0], projection, g, f)) == 0
        c.append(b**2*trace(B, B, projection, g, f)
                 + at*trace(electric[0], electric[0], projection, g, f))
        trow, srow = 0, 0
        for shift, h in ((-1, before), (1, after)):
            u, v = g*a**(-shift), f*a**shift
            trow += shift*h*trace(space[0], electric[0], projection, u, v)/2
            srow += shift*(b**2*trace(B*time, B, projection, u, v)
                           + h*trace(electric[0]*time, electric[0], projection, u, v))/2
        tau.append(trow)
        supercurrent.append(srow)
    first = (after/a-a*before)/2
    second = (a*after-before/a)/2
    magnetic = 8*b**2*(g*g*first+f*f*second)
    correction = 8*at*g*f*(first+second)
    assert sp.expand(c[0]*tau[1]-c[1]*tau[0]-magnetic-correction) == 0
    assert sp.expand(supercurrent[1]*tau[0]-supercurrent[0]*tau[1]-(a-1/a)*magnetic/2) == 0
    # The cosine and sine coefficient vectors at phases 0, 2pi/3, 4pi/3.
    frame = sp.Matrix([[1, 0], [-sp.Rational(1, 2), sp.sqrt(3)/2],
                       [-sp.Rational(1, 2), -sp.sqrt(3)/2]])
    assert frame.T*frame == 3*sp.eye(2)/2
    for n in range(36, 361, 3):
        k = min(range(1,n,3), key=lambda x: abs(4*x-n))
        assert abs(4*k-n) <= 6 and 6*k >= n and 3*k <= n
        for j in range(3):
            phases = [(k*(s+j*(n//3))) % n for s in range(n)]
            assert sorted(phases) == sorted((-p) % n for p in phases)
    print("Exact spin traces, both determinants, phase frame and 109 periodicity checks passed.")


if __name__ == "__main__":
    run()
