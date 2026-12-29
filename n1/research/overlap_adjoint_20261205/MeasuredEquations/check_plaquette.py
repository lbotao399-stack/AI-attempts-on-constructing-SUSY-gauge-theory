"""Two-link test for a high-weight equation and a measured plaquette.

Exact rational Laurent coefficient identities and an independent direct
SU(2) differentiation on finite tori. No inference of a continuum rate.
"""
from collections import Counter
from fractions import Fraction as F
from math import cos, sin, sqrt
from random import Random


def polynomial_test():
    def mul(a, b):
        out = Counter()
        for j, x in a.items():
            for k, y in b.items():
                out[j+k] += x*y
        return {j: x for j, x in out.items() if x}

    diff = {1: F(1, 2), -1: -F(1, 2)}
    adj = {j: -x for j, x in diff.items()}
    zm = {0: 1, -1: 1}
    if mul(adj, {0: 1, -1: -1}) != mul(zm, {0: 1, 1: -F(1, 2), -1: -F(1, 2)}):
        raise ArithmeticError("gradient identity")
    power = {0: 1}
    step = mul(diff, adj)
    for j in range(231):
        p = mul({1: 1, -1: -1}, power)
        if max(p) != 2*j+1 or p[max(p)] != F(-1, 4)**j:
            raise ArithmeticError(("Laurent pivot", j))
        power = mul(power, step)
    print("exact: symmetrized leading identity and 231 nonzero Laurent pivots")


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def times(c, a):
    return tuple(c*x for x in a)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    r, s, t = b
    return (y*t-z*s, z*r-x*t, x*s-y*r)


def qmul(a, b):
    x, u = a[0], a[1:]
    y, v = b[0], b[1:]
    return (x*y-dot(u, v), *add(add(times(x, v), times(y, u)), cross(u, v)))


def inv(q):
    return (q[0], *times(-1, q[1:]))


def rotate(q, v):
    return qmul(qmul(q, (0, *v)), inv(q))[1:]


def exponential(v):
    n = sqrt(dot(v, v))
    return (cos(n), *times(sin(n)/n if n else 1, v))


def scale(a, v):
    return {x: times(a, w) for x, w in v.items()}


def plus(u, v):
    return {x: add(w, v[x]) for x, w in u.items()}


def inner(u, v):
    return sum(dot(w, v[x]) for x, w in u.items())


class Torus:
    def __init__(self, size, links):
        self.size = size
        self.L = links
        self.sites = list(links[0])

    def shift(self, x, axis, n):
        y = list(x)
        y[axis] = (y[axis]+n) % self.size[axis]
        return tuple(y)

    def step(self, x, k):
        axis = abs(k)-1
        if k > 0:
            return self.L[axis][x], self.shift(x, axis, 1)
        y = self.shift(x, axis, -1)
        return inv(self.L[axis][y]), y

    def plaquette(self, x, first=1, second=2):
        q = (1, 0, 0, 0)
        for k in [first, second, -first, -second]:
            v, x = self.step(x, k)
            q = qmul(q, v)
        return q

    def transport(self, v, k):
        def one(x):
            u, y = self.step(x, k)
            return rotate(u, v[y])
        return {x: one(x) for x in self.sites}

    def Y(self, v):
        return plus(v, self.transport(v, -1))

    def D(self, v):
        return scale(.5, plus(self.transport(v, 2), scale(-1, self.transport(v, -2))))

    def Q(self, v, coefficients):
        y = scale(coefficients[-1], v)
        for c in reversed(coefficients[:-1]):
            y = plus(scale(c, v), scale(-1, self.D(self.D(y))))
        return y

    def clover(self):
        # Four independent oriented products. Components in T_a=-i σ_a/2.
        out = {}
        for x in self.sites:
            v = (0, 0, 0)
            for k, l in [(1, 2), (2, -1), (-1, -2), (-2, 1)]:
                v = add(v, self.plaquette(x, k, l)[1:])
            out[x] = times(.5, v)
        return out

    def vary(self, P, eps):
        # Left and right derivatives, no averaging. P is frozen.
        varied = {}
        for x in self.sites:
            a = exponential(times(eps/2, P[x]))
            b = exponential(times(eps/2, P[self.shift(x, 0, 1)]))
            varied[x] = qmul(a, qmul(self.L[0][x], b))
        return Torus(self.size, (varied, self.L[1]))

    def neighborhood(self, x):
        return (x, self.shift(x, 1, 1), self.shift(x, 1, -1), self.shift(x, 0, 1))

    def data(self, c, soft):
        plaquettes = {x: self.plaquette(x) for x in self.sites}
        u = {x: q[1:] for x, q in plaquettes.items()}
        # The soft branch checks all radial Jacobian terms. The flat branch
        # is exactly the small-field plateau of the cap used in the proof.
        r = {x: 1/(1+soft*sum(dot(u[z], u[z]) for z in self.neighborhood(x)))
             for x in self.sites}
        b = {x: times(r[x], v) for x, v in u.items()}
        q = self.Q(b, c)
        return .5*inner(b, q), plaquettes, u, r, b, q

    def compare(self, c, soft):
        value, pl, u, r, b, q = self.data(c, soft)
        C = self.clover()
        C2 = scale(.5, self.Y(plus(u, self.transport(u, -2))))
        error = plus(C, scale(-1, C2))
        if inner(error, error) > 1e-24:
            raise ArithmeticError("oriented clover")
        P = self.D(self.Q(C, c))
        first, second = {}, {}
        # Transpose of a genuinely overlapping (even asymmetric) cap.
        weights = Counter()
        for x in self.sites:
            for z in self.neighborhood(x):
                weights[z] -= 2*soft*r[x]**2*dot(u[x], q[x])
        for x in self.sites:
            v = add(times(r[x], q[x]), times(weights[x], u[x]))
            first[x] = add(times(pl[x][0], v), cross(u[x], v))
            second[x] = add(times(pl[x][0], v), cross(v, u[x]))
        grad = scale(.5, self.Y(plus(first, scale(-1, self.transport(second, -2)))))
        exact = inner(P, grad)
        eps = .00002
        right = self.vary(P, eps).data(c, soft)[0]
        left = self.vary(P, -eps).data(c, soft)[0]
        finite = (right-left)/(2*eps)
        relerr = abs(finite-exact)/max(abs(exact), abs(value), 1e-30)
        if relerr >= 2e-8:
            raise ArithmeticError(("two-link derivative", finite, exact, relerr))
        col = scale(2, self.D(self.Q(self.Y(b), c)))
        predicted = inner(col, col)/8
        if predicted <= 0:
            raise ArithmeticError("empty fixture")
        return relerr, abs(exact-predicted)/predicted


def group_test():
    rng = Random(305)
    size = (6, 16)
    data = [{(i, j): tuple(rng.uniform(-1, 1) for _ in range(3))
             for i in range(size[0]) for j in range(size[1])} for _ in range(2)]
    errors = []
    for coefficients in [(1,), (0, 1), (1, -.35, .07)]:
        differences = []
        for h in [1e-3, 1e-4, 1e-5]:
            U = Torus(size, [{x: exponential(times(h, v)) for x, v in axis.items()}
                             for axis in data])
            for cap in (0, .7/h**2):
                err, diff = U.compare(coefficients, cap)
                errors.append(err)
                if not cap:
                    differences.append(diff)
        if differences[-1] > 2e-4 or differences[-1] >= differences[0]/20:
            raise ArithmeticError(("quadratic power", differences))
    print("SU(2):", len(errors), "two-link checks, max relative error", f"{max(errors):.3g}")


if __name__ == "__main__":
    polynomial_test()
    group_test()
