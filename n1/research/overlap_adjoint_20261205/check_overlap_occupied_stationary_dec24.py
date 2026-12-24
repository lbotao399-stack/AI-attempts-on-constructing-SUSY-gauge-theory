"""Small exact tests of the two-phase screening sum and mixed fluctuations.

The fixtures use symbolic polynomials over the rationals. No integrations
over interacting lattice fields or assertions of uniformity are made.
"""
from collections import Counter
from math import factorial
import sympy as s

counts = Counter()


def same(key, a, b=0):
    diff = s.expand(a-b)
    if diff != 0:
        raise ArithmeticError((key, a, b, diff))
    counts[key] += 1


def screening():
    # Fundamental generator, adjoint Casimir, then 2 by 2 chiral blocks.
    sigma = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]),
             s.diag(1, -1)]
    axis = [s.I*t for t in sigma]
    for i, x in enumerate(axis):
        for j, y in enumerate(axis):
            same("fundamental metric", -s.trace(x*y)/2, int(i == j))
        adj = s.Matrix(3, 3, lambda i, j:
                       -s.trace(axis[i]*(x*axis[j]-axis[j]*x))/2)
        same("adjoint trace", -s.trace(adj**2), 8)
    p = s.symbols("p0:4", real=True)
    q = s.Symbol("q", real=True)
    D = [s.I*s.eye(2)]+sigma
    for i, d in enumerate(D):
        for j, c in enumerate(D):
            z = d*c.H+c*d.H-2*int(i == j)*s.eye(2)
            for a in z:
                same("chiral Clifford", a)
    A = sum((v*d/2 for v, d in zip(p, D)), s.zeros(2))
    even = []
    r2 = s.symbols("r2", positive=True)
    for i in (0, 1):
        phases = []
        for direction in (1, -1):
            k = direction*q
            V = D[1]/2
            H = V*A.H+(A+k*D[i]/2)*V.H
            norm = s.expand(s.trace(H*H.H))
            same("first trace spin", 16*norm, 2*(4*p[1]**2+k**2+4*int(i == 1)*p[1]*k))
            # 16 from the inverse pair. Leave the color trace out.
            phases.append(16*norm/(r2*(r2+2*p[i]*k+k**2)))
        even.append(s.series(sum(phases), q, 0, 3).removeO().expand())
    same("constant difference", (even[0]-even[1]).coeff(q, 0))
    same("odd difference", (even[0]-even[1]).coeff(q, 1))
    same("even bubble", (even[0]-even[1]).coeff(q, 2)/4,
         16*p[1]**2*(p[0]**2-p[1]**2)/r2**4+8*p[1]**2/r2**3)
    avg = 16*s.Rational(1, 24)-16*s.Rational(1, 8)+8*s.Rational(1, 4)
    same("angular coefficient", 8*avg/8, s.Rational(2, 3))
    same("net stationary coefficient", 11*s.Rational(8, 24)-8*s.Rational(1, 12), 3)
    same("lower center slope", s.Rational(9, 11)-s.Rational(3, 44), s.Rational(3, 4))


def moment(n):
    if n % 2:
        return 0
    return factorial(n)//(factorial(n//2)*2**(n//2))


def mixed():
    x, y, b, c, g = s.symbols("x y b c g")

    def mean(poly):
        return s.expand(sum(a*moment(i)*moment(j)
                            for (i, j), a in s.Poly(poly, x, y).terms()))

    def cov(p, q):
        return s.expand(mean(p*q)-mean(p)*mean(q))

    for k in (1, 2, 5):
        # Z has a nondiagonal covariance. Two comparison channels multiply
        # distinct particle-hole monomials with nonzero exterior product.
        lift = s.Matrix([[k, 1], [1, k+1]])
        C = lift*lift.T
        H = C.inv()
        Z = lift*s.Matrix([x, y])
        gauge = s.Matrix([b**2+2*b*c-k*c**2, k*b**2-3*b*c+2*c**2])
        nu = s.Matrix([c**2+k*b*c, (k+1)*b**2-c**2])
        # The residual fine force equals the true force plus H*nu.
        # A harmonic cubic has no tadpole in the whitened coordinates.
        cubic = ((b+c)**3 + g*Z.dot(gauge+H*nu)
                 + g**2*((b-k*c)*x*y+b*(x**2-y**2))
                 + g**3*((k+1)*x**3-3*(k+1)*x*y**2+3*x*x*y-y**3))
        for i in range(2):
            for j in range(2):
                same("Gaussian covariance", mean(Z[i]*Z[j]), C[i, j])
        W1 = []
        for j in range(1, 6):
            t = s.Matrix([j, 2*j-k])
            linear = g*t.dot(Z)
            W1.append(linear)
            # The background part of W2 cancels the exact stationary
            # displacement -C*gauge. Keep independent quadratic noise.
            M = s.Matrix([[j, 1], [1, k-j]])
            second = (t.dot(C*gauge)+g*b*Z[1]+g**2*Z.dot(M*Z))
            cross = s.cancel(cov(linear, cubic)/g**2)
            same("mixed covariance", cross, t.dot(C*gauge+nu))
            remains = s.expand(mean(second)+t.dot(nu)-cross)
            same("stationary shift", remains, g**2*s.trace(M*C))
            if s.expand(mean(second)+t.dot(nu)-remains) == 0:
                raise AssertionError("mixed term was immaterial")
            counts["omitted covariance rejected"] += 1
        def multiply(a, d):
            out = {}
            for l, left in a.items():
                for r, right in d.items():
                    if l & r:
                        continue
                    parity = sum((r & ((1 << m)-1)).bit_count()
                                 for m in range(4) if l & (1 << m))
                    out[l | r] = out.get(l | r, 0)+(-1)**parity*left*right
            return out

        for i, u in enumerate(W1):
            for j, v in enumerate(W1):
                # Coefficient of (p1 h1)(p2 h2) in the half variance,
                # compared against a direct expansion of the exponential.
                raw = {3: u, 12: v}
                sq = multiply(raw, raw)
                expected = {l: mean(data) for l, data in raw.items()}
                answer = (mean(sq[15])-multiply(expected, expected)[15])/2
                left = s.Matrix([i+1, 2*(i+1)-k])
                right = s.Matrix([j+1, 2*(j+1)-k])
                same("four-leg coefficient", answer, g**2*left.dot(C*right))
                reversed_slots = {5: u, 10: v}
                same("interleaved slots", mean(multiply(reversed_slots, reversed_slots)[15]),
                     -2*g**2*left.dot(C*right))
                if i == j and mean(u*v) == 0:
                    raise AssertionError("missing nonzero four-leg test")


if __name__ == "__main__":
    screening()
    mixed()
    print(dict(counts))
    print("PASS", sum(counts.values()), "exact checks")
