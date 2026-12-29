"""Independent finite checks of the measured equation algebra, using integers.

No inverse of the skew Gaussian is used. Link directions on a compact
two-dimensional integration fixture are (1-t²)∂t and (1-s²)∂s.
Their divergences replace the weight derivative of the Haar calculation.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod


@lru_cache(None)
def sign(a, b):
    """Exterior shuffle. Bits of the first monomial precede the second."""
    if a & b:
        return 0
    if not a:
        return 1
    bit = a & -a
    return (-1)**bin(b & (bit-1)).count('1') * sign(a ^ bit, b)


class Poly:
    """(exterior bit mask, degree in t, degree in s) -> coefficient."""
    def __init__(self, data):
        self.data = {m: c for m, c in data.items() if c}

    def __bool__(self):
        return bool(self.data)

    def __eq__(self, other):
        return self.data == const(other).data

    def __add__(self, other):
        out = self.data.copy()
        for m, c in const(other).data.items():
            out[m] = out.get(m, 0) + c
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.data.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = {}
        for (a, i, j), c in self.data.items():
            for (b, k, l), d in const(other).data.items():
                if not a & b:
                    m = (a | b, i+k, j+l)
                    out[m] = out.get(m, 0) + c*d*sign(a, b)
        return Poly(out)

    def __rmul__(self, other):
        return const(other) * self

    def half(self):
        if any(c % 2 for c in self.data.values()):
            raise ValueError("nonintegral half")
        return Poly({m: c//2 for m, c in self.data.items()})

    def delete(self, k):
        bit = 1 << k
        return Poly({(m ^ bit, i, j): c*sign(bit, m ^ bit)
                     for (m, i, j), c in self.data.items() if m & bit})

    def link(self, k):
        out = Counter()
        for (m, i, j), c in self.data.items():
            n = (i, j)[k]
            if n:
                out[(m, i-(1-k), j-k)] += n*c
                out[(m, i+(1-k), j+k)] -= n*c
        return Poly(out)

    def average(self):
        out = Counter()
        for (m, i, j), c in self.data.items():
            if i % 2 == 0 and j % 2 == 0:
                out[(m, 0, 0)] += Fraction(c, (i+1)*(j+1))
        return Poly(out)

    def top(self, mask):
        # In every use the integrated variables are consecutive first bits.
        return Poly({(m ^ mask, i, j): c for (m, i, j), c in self.data.items()
                     if m & mask == mask})

    def exp(self):
        # Every input is even, with at least one odd generator per term.
        if any(not m or bin(m).count('1') % 2 for m, _, _ in self.data):
            raise ValueError("not nilpotent even")
        return prod((1 + Poly({m: c}) for m, c in self.data.items()), start=ONE)


def const(c):
    return c if isinstance(c, Poly) else Poly({(0, 0, 0): c})


def atom(i):
    return Poly({(1 << i, 0, 0): 1})


ONE = const(1)
I = range(4)
X = [atom(i) for i in I]
chi = [atom(i+4) for i in I]
xi, zeta, eta, nu, g1, g2 = [atom(i+8) for i in range(6)]
t = Poly({(0, 1, 0): 1})
s = Poly({(0, 0, 1): 1})
gamma = 3
C = [[const(int(i % 2 == 0 and j == i+1) - int(j % 2 == 0 and i == j+1))
      for j in I] for i in I]
Ci = [[-c for c in row] for row in C]


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), const(0))


def mv(A, y):
    return [dot(row, y) for row in A]


def tr(A):
    return list(zip(*A))


def mm(A, B):
    return [mv(tr(B), row) for row in A]


def add(x, y):
    return [a+b for a, b in zip(x, y)]


def form(x, A):
    return dot(x, mv(A, x)).half()


def indices(m):
    return (i for i in I if m & (1 << i))


def basis(m):
    return Poly({(m, 0, 0): 1})


class Fixture:
    def __init__(self, rank, restricted=False):
        # A unitriangular congruence keeps rank constant, including rank two
        # with a moving null space. D is constrained by (CD)^T = -CD.
        U = [[1, t, 0, s], [0, 1, 1+s, t*s], [0, 0, 1, s], [0, 0, 0, 1]]
        J = [[C[i][j]*(i < rank) for j in I] for i in I]
        A = mm(mm(tr(U), J), U)
        self.D = mm(Ci, A)
        self.A = A
        self.K = [[a-b for a, b in zip(row, dr)]
                  for row, dr in zip(Ci, mm(self.D, Ci))]
        self.f = [xi, (t+1)*zeta, s*xi+zeta, t*s*zeta]
        self.r = [t*eta, nu, eta+s*nu, s*eta]
        self.p = mv(Ci, add(self.f, self.r))
        birth = (s+t*t)*eta*nu
        gauge = (t*s+s)*g1*g2
        self.S = gauge - birth - dot(self.f, mv(Ci, self.r)) - form(self.r, Ci)
        if restricted:
            # Forbid every scalar pair touching xi, retaining its full column.
            self.S -= xi*self.S.delete(8)
        self.body = self.S.exp() * (-dot(self.r, X)).exp()
        self.shifted = [a+b for a, b in zip(X, self.p)]
        self.words = [prod((self.shifted[i] for i in indices(m)), start=ONE)
                      for m in range(16)]
        self.dx = mv(self.D, X)
        self.mix = mv(self.D, mv(Ci, self.f))
        self.gluino = [-a-b for a, b in zip(mv(Ci, self.r), self.mix)]
        self.gauge = []
        self.contact = []
        for k in range(2):
            b = [[a.link(k) for a in row] for row in self.D]
            B = mm(b, Ci)
            q = (-2*(t, s)[k] - form(X, mm(C, b))
                 + sum(b[i][i] for i in I).half())
            self.gauge.append((q, mv(b, X), B))
            df = [a.link(k) for a in self.f]
            dr = [a.link(k) for a in self.r]
            u = add(dr, mv(tr(b), self.f))
            v = mv(Ci, add(df, u))
            j = self.S.link(k) + dot(dr, self.p) + form(self.f, B)
            if not restricted:
                bare = (gauge-birth).link(k) - dot(df, mv(Ci, self.r)) + form(self.f, B)
                check('quadratic contact', j, bare)
            self.contact.append((j-dot(u, X), v))

        # Independent extraction in two ordinary Berezin alphabets. Pf(-C)=1.
        gaussian = (form(X, A)-form(chi, C)).exp()
        self.moments = []
        for m in range(16):
            word = prod((X[i]+chi[i] for i in indices(m)), start=ONE)
            value = (word*gaussian).top(255)
            self.moments.append((-1)**(bin(m).count('1')//2)*value)
        # Physical sources ξ,η and a polarization θ all equal i times the
        # corresponding test variables here. Only even total words survive.
        raw_quad = gauge-birth+form(self.f, mm(self.D, Ci))
        raw_linear = dot(add(self.r, mv(tr(self.D), self.f)), X)
        self.raw = raw_quad.exp()*gaussian
        self.raw_terms = [ONE]
        for n in range(1, 5):
            term = raw_linear*self.raw_terms[-1]
            if any(c % n for c in term.data.values()):
                raise ValueError("factorial")
            self.raw_terms.append(Poly({m: c//n for m, c in term.data.items()}))

    def subst(self, Q, words):
        out = Counter()
        for (m, i, j), c in Q.data.items():
            rest = m & ~15
            for (n, a, b), d in words[m & 15].data.items():
                if not n & rest:
                    out[(n | rest, i+a, j+b)] += c*d*sign(n, rest)
        return Poly(out)

    def M(self, Q):
        return self.body*self.subst(Q, self.words)

    def omega(self, Q):
        return self.subst(Q, self.moments)

    def independent(self, m):
        # Put each raw ordinary/equation coefficient through the original
        # Gaussian, before eliminating the centered auxiliary alphabet.
        degree = bin(m).count('1')
        word = prod((X[i]+chi[i] for i in indices(m)), start=ONE)
        total = const(0)
        for n, term in enumerate(self.raw_terms):
            if (degree+n) % 2:
                continue
            # Q has physical letters -i(λ+χ), raw measured letters occur
            # with i. Move no odd measured sources past the physical word.
            total += (-1)**(degree+(degree+n)//2)*(word*term*self.raw).top(255)
        return total

    def L(self, k, Q):
        ds = [Q.delete(i) for i in I]
        if k < 4:
            return self.dx[k]*Q - dot(self.K[k], ds)
        q, bX, B = self.gauge[k-4]
        two = sum((B[i][j]*ds[j].delete(i) for i, j in combinations(I, 2)), const(0))
        return gamma*(Q.link(k-4) + q*Q - dot(bX, ds) + two)

    def delta(self, k, Q):
        if k < 4:
            return self.gluino[k]*Q
        h, v = self.contact[k-4]
        return gamma*(h*Q + dot(v, [Q.delete(i) for i in I]))


counts = Counter()


def check(family, actual, expected):
    diff = actual-expected
    if diff:
        raise AssertionError((family, len(diff.data), list(diff.data.items())[:6]))
    counts[family] += 1


def single(F, restricted):
    for m in range(16):
        if not restricted:
            check('raw integral', F.omega(F.M(basis(m))), F.independent(m))
        Q = (1+t*s)*basis(m)
        for k in range(6):
            check('conjugation on basis', F.L(k, F.M(Q)) - F.M(F.L(k, Q)),
                  F.M(F.delta(k, Q)))
            check('unmeasured equation', F.omega(F.L(k, Q)).average(), 0)
            check('integrated measured equation',
                  F.omega(F.M(F.L(k, Q) + F.delta(k, Q))).average(), 0)



def parity(k):
    return int(k < 4)


def comm(F, ks, Q):
    """Direct iterated graded commutator applied to Q, including M."""
    if not ks:
        return F.M(Q)
    k, *tail = ks
    order = parity(k)*sum(map(parity, tail))
    return F.L(k, comm(F, tail, Q)) - (-1)**order*comm(F, tail, F.L(k, Q))


def inside(F, ks, Q):
    """Independent recursion from the two explicit generators, without M."""
    k, *tail = ks
    if not tail:
        return F.delta(k, Q)
    order = parity(k)*sum(map(parity, tail))
    R = inside(F, tail, Q)
    return F.delta(k, R) + F.L(k, R) - (-1)**order*inside(F, tail, F.L(k, Q))


def transposed(F, ks, Q):
    exponent = len(ks) + sum(parity(a)*parity(b) for a, b in combinations(ks, 2))
    for k in ks:
        Q = F.L(k, Q)
    return (-1)**exponent*F.omega(F.M(Q)).average()


def multiple(F):
    for ks, m in [((0, 2), 3), ((4, 4), 7), ((4, 5), 9),
                  ((1, 4, 2), 11), ((4, 0, 5), 14)]:
        Q = (s+t*t)*basis(m)
        left = comm(F, ks, Q)
        new = inside(F, ks, Q)
        check('iterated generators', left, F.M(new))
        check('weak transposition', F.omega(left).average(), transposed(F, ks, Q))
        check('no free link derivative', inside(F, ks, t*s*Q), t*s*new)
        check('positive external degree',
              Poly({u: c for u, c in new.data.items() if u[0] < 256}), 0)


def subsets(indices):
    for n in range(len(indices)+1):
        yield from combinations(indices, n)


def separated(F):
    # At D = 0 the odd equations delete indices 1 and 3. Other multipliers
    # omit those variables and depend on disjoint link directions. A gauge
    # measurement and ordinary source rows depend on BOTH directions.
    # Vary the row parities by adjoining spectator exterior generators.
    for keys, extra in [((0, 4, 2, 5), (0, 0, 0, 0)),
                        ((5, 2, 4, 0), (1, 1, 1, 1)),
                        ((4, 2, 0, 5), (0, 0, 1, 1)),
                        ((2, 0, 5, 4), (1, 0, 1, 0))]:
        P = [{0: X[1], 2: X[3], 4: ONE, 5: s}[k]*(atom(i+14) if e else ONE)
             for i, (k, e) in enumerate(zip(keys, extra))]
        R = [F.L(k, p) for k, p in zip(keys, P)]
        p = [(parity(k)+e) % 2 for k, e in zip(keys, extra)]
        Q = X[0]*X[2]
        pieces = {}
        for J in subsets(I):
            n = sum(p[i]*parity(keys[j]) for i, j in combinations(J, 2))
            n += sum(extra[i]*extra[j] for i, j in combinations(I, 2)
                     if i not in J and j in J)
            word = prod((P[i] for i in J), start=ONE)
            word *= prod((R[i] for i in I if i not in J), start=Q)
            ks = [keys[i] for i in J]
            pieces[J] = (-1)**n*F.omega(comm(F, ks, word)).average()
            if not pieces[J]:
                raise AssertionError(('vacuous separated test', keys, extra, J))
            check('separated primitive', pieces[J], (-1)**len(J)*pieces[()])
        completed = {}
        for A in subsets(I):
            completed[A] = sum((pieces[J] for J in subsets(A)), const(0))
            if A:
                check('all partial completions', completed[A], 0)
            inverse = sum(((-1)**(len(A)-len(J))*completed[J] for J in subsets(A)),
                          const(0))
            check('inverse transform', inverse, pieces[A])


if __name__ == '__main__':
    for rank in (0, 2, 4):
        for restricted in (False, True):
            fixture = Fixture(rank, restricted)
            single(fixture, restricted)
            multiple(fixture)
            if not rank and not restricted:
                separated(fixture)
    print(dict(counts))
