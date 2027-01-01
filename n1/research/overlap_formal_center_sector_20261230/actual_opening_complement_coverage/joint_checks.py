"""Exact algebra and adversarial checks for Payment and Collective.

These are finite identity and indexing checks. They do not evaluate
the physical gauge integral or certify asymptotic spectral hypotheses.
"""
from itertools import product
from math import prod
from fractions import Fraction as F
import sympy as s


def mirror():
    count = cuts = 0
    for n in range(2, 13, 2):
        def walls(a):
            return sum(x != y for x, y in zip(a, a[1:]+a[:1]))
        for word in product((0, 1), repeat=n):
            count += 1
            for j in range(n):
                if word[j] == word[j-1]:
                    continue
                cuts += 1
                w = word[j:]+word[:j]
                u, v = w[:n//2], w[n//2:]
                a, b = u+u[::-1], v[::-1]+v
                assert sum(a)+sum(b) == 2*sum(w)
                assert walls(a)+walls(b) == 2*(walls(w)-1-(w[n//2-1] != w[n//2]))
    assert (count, cuts) == (5460, 30948)
    print('P3 patterns and strict cuts', count, cuts)


def incidence():
    for n in (4, 8, 12):
        sites = list(product(range(0, n, 4), repeat=4))

        def hop(x, d):
            return tuple((a+int(i == d)) % n for i, a in enumerate(x))

        def face(x, a, b):
            return frozenset(((x, a), (hop(x, a), b), (hop(x, b), a), (x, b)))

        def incident(x, a):
            for b in range(4):
                if a != b:
                    yield face(x, a, b)
                    y = tuple((v-int(i == b)) % n for i, v in enumerate(x))
                    yield face(y, a, b)
        marks = {(x, 0) for x in sites}
        assert len(set(f for x in sites for f in incident(x, 0))) == 6*len(sites)
        for x in sites:
            assert (face(x, 0, 1) & marks) == {(x, 0)}
            assert not face(hop(x, 2), 0, 1) & marks
            assert not face(x, 2, 3) & marks
            assert face(x, 0, 2) & marks  # illegal exterior choice
    print('P4-P6 marked arrays checked for N=4,8,12 with overlap trap')


def ordered():
    # With fixed hot set, require each cold mark to hit an
    # earlier-data-dependent singleton. A cyclic rule fails.
    count = 0
    for m in range(1, 6):
        for mask in product((0, 1), repeat=m):
            hits = 0
            for a in product(range(3), repeat=m):
                if all(mask[i] or a[i] == sum(a[:i]) % 3 for i in range(m)):
                    hits += 1
            assert hits == 3**sum(mask)
            count += 1
    assert sum(a == b and b == a for a,b in product(range(3), repeat=2)) == 3 > 1
    p, x = F(1, 9), F(7, 2)
    for m in range(1, 10):
        assert sum((p*x)**sum(w) for w in product((0,1), repeat=m)) == (1+p*x)**m
    print('P6 ordered rules and P7 exact powerset expansion', count)


def tree():
    # All SU(2) quaternion subgroup elements on a 3-edge cycle.
    group = [(a, b, c, d) for a,b,c,d in product((-1,0,1), repeat=4)
             if abs(a)+abs(b)+abs(c)+abs(d) == 1]

    def mul(p, q):
        a,b,c,d = p
        w,x,y,z = q
        return (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y,
                a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w)

    def inv(p):
        a,b,c,d = p
        return a,-b,-c,-d

    def step(u, r, h):
        gs = [(1,0,0,0)]
        for i in range(2):
            gs.append(mul(inv(r[i]), mul(gs[i], u[i])))
        out = []
        for i,v in enumerate(u):
            a,b = gs[i],gs[(i+1)%3]
            w = mul(a,mul(v,inv(b)))
            if i < 2:
                assert w == r[i]
            out.append(mul(inv(a),mul(mul(w,h),b)))
        return tuple(out)
    r = ((0,1,0,0), (0,0,1,0))
    h = (0,0,0,1)
    rp = tuple(mul(v,h) for v in r)
    seen = set()
    for u in product(group,repeat=3):
        f = step(u,r,h)
        seen.add(f)
        assert step(f,rp,inv(h)) == u
    assert len(seen) == 512
    print('K1 noncommuting frame bijections', len(seen))


def compression():
    # K6 with a complex, nonnormal hard compression.
    t = s.symbols('t', real=True)
    y = s.Matrix([[1+t,2*s.I,t],[0,2+s.I*t,3],[1+t*t,1,2-t]])
    y0 = y.subs(t,0)
    assert y0.H*y0 != y0*y0.H
    inv = y0.inv()
    a = (inv*y.diff(t,2).subs(t,0)-(inv*y.diff(t).subs(t,0))**2).trace()
    logabs = s.log(s.expand(y.det()*s.conjugate(y.det())))/2
    assert s.simplify(s.re(a)-logabs.diff(t,2).subs(t,0)) == 0
    count = 0
    vals = [F(0),F(1,7),F(1,3),F(4,5),F(1)]
    r = F(1,3)
    for z in product(vals,repeat=4):
        d = sorted(z*2)
        k = sum(i <= r for i in d)
        for j in range(3):
            assert prod(d[2*j:]) <= prod(d[k:])*r**(k-2*j)
            count += 1
    # K7 after arbitrary left/right rational changes of singular bases.
    g = s.eye(4)
    g[0,0], g[1,1] = s.Rational(3,5), s.Rational(3,5)
    g[0,1], g[1,0] = s.Rational(4,5), -s.Rational(4,5)
    h = s.eye(4).permute_rows([1,3,0,2])
    assert g.T*g == h.T*h == s.eye(4)
    for v in product(vals, repeat=4):
        x = g*s.diag(*[s.Rational(i) for i in v])*h
        for k in range(5):
            assert abs(x[k:,k:].det())*prod(sorted(v)[:k]) <= abs(x.det())
            count += 1
    print('K6 trace and K7 full-slot products', count)


if __name__ == '__main__':
    mirror()
    incidence()
    ordered()
    tree()
    compression()
