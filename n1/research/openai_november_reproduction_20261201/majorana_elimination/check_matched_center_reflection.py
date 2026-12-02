"""Verify the geometry and spin traces used in the full center average."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy


blade = runpy.run_path(str(Path(__file__).with_name('check_ward_flux_orientation.py')))['blade']


def translate(x, mu, n, delta=1):
    out = list(x)
    out[mu] = (out[mu]+delta)%n
    return tuple(out)


def reflect(x, n):
    return (*x[:2], -x[2]%n, x[3])


def reflection_checks():
    # Center faces are unoriented. A reflected direction-two edge is based
    # one step earlier, so a leaf must transform together with its vertex.
    def edge(x, mu, n):
        base = reflect(x,n)
        return (translate(base,mu,n,-1) if mu == 2 else base, mu)

    def face(x, mu, nu, n):
        return {(x,mu), (translate(x,mu,n),nu), (translate(x,nu,n),mu), (x,nu)}

    def leaves(x, mu, nu, n):
        for i,j in product((0,-1),repeat=2):
            base = translate(translate(x,mu,n,i),nu,n,j)
            yield base[0], face(base,mu,nu,n)

    for n in (36,39):
        for x in product((0,1,n-1),repeat=4):
            for mu,nu in ((0,1),(1,2)):
                mapped = {(t,frozenset(edge(y,i,n) for y,i in f))
                          for t,f in leaves(x,mu,nu,n)}
                target = {(t,frozenset(f)) for t,f in leaves(reflect(x,n),mu,nu,n)}
                assert mapped == target
    for projection in ((), (0,)):
        for sink, probe in (((0,1),(1,2)), ((1,2),(0,1)), ((1,),(1,2)),
                            ((0,1,2),(0,1))):
            for middle in ((),(0,),(1,),(2,),(3,)):
                sign, bits = blade(*(projection+sink+middle+probe))
                if bits == 0:
                    assert middle == (2,) and sign in (-1,1)


def pulse_support():
    count = 0
    for n in range(36, 421, 3):
        t = n//3
        d = t//3
        k = d//2
        starts = (0,d,2*d,t)
        support = {p:{(p+j)%n for j in range(k+1)} for p in starts}
        for h in (t-1,t,t+1):
            pairs = {(p,z) for p,z in product(starts,repeat=2)
                     if any((v+h)%n in support[z] for v in support[p])}
            assert pairs == {(0,t)}
            count += 1
    print(count, 'cyclic clover overlaps, on even and odd periods')


def check_mixture():
    for w, za, zb in product((F(i,8) for i in range(9)), (F(3,2),F(1)), (F(7,4),F(2))):
        z = w*za+(1-w)*zb
        r = (w*za-(1-w)*zb)/z
        def rows(sign):
            return [sign*2, sign*3, 5-sign*2, -7-sign*3]
        tau1,tau2,s1,s2 = [(w*za*x+(1-w)*zb*y)/z for x,y in zip(rows(1),rows(-1))]
        assert s2*tau1-s1*tau2 == r*(-7*2-5*3)
        root = zb/(za+zb)
        assert root*za-(1-root)*zb == 0


if __name__ == '__main__':
    reflection_checks()
    pulse_support()
    check_mixture()
    print('reflected center leaves, Clifford cross traces and vacuum-weighted mixtures passed')
