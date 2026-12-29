"""Exact finite tests for (5)–(11). No appeal to a formal inverse covariance."""
from collections import Counter
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from math import factorial, prod
from pathlib import Path

spec = spec_from_file_location("measured", Path(__file__).resolve().parents[1] / "check_measured.py")
m = module_from_spec(spec)
spec.loader.exec_module(m)
X, atom, ONE, t, s = m.X, m.atom, m.ONE, m.t, m.s
ZERO = m.const(0)
counts = Counter()


def check(tag, condition):
    if not condition:
        raise AssertionError(tag)
    counts[tag] += 1


def equal(tag, left, right):
    diff = left - right
    if diff:
        raise AssertionError((tag, len(diff.data), list(diff.data.items())[:3]))
    counts[tag] += 1


def physical(f, k, P, p, Q, expon=False):
    """Formula (6), optionally on a single copy of the exponent as in (7)."""
    d = [Q.delete(i) for i in m.I]
    if k < 4:
        return (-1)**p * P * m.dot(f.K[k], d)
    _, bx, B = f.gauge[k-4]
    # The two contractions here run over the whole ordered square. L in the
    # separate fixture instead uses only the upper triangle for the double hit.
    two, mixed = ZERO, ZERO
    for i, j in product(m.I, repeat=2):
        two += B[i][j] * (d[j].delete(i) + (d[i]*d[j] if expon else ZERO))
        mixed += B[i][j] * P.delete(i) * d[j]
    return -m.gamma * (P*Q.link(k-4) - P*m.dot(bx, d) +
                       (-1)**p*mixed + P*two.half())


def emit(source, parity, value):
    """Adjoin and then strip the front source using exterior differentiation."""
    z = atom(source)
    if not parity:
        z *= atom(source+1)
    out = (z*value).delete(source)
    return out if parity else out.delete(source+1)


def identity_checks():
    cross, same_face, output = 0, 0, 0
    a, b, c, d = (atom(i) for i in range(14, 18))
    for rank in (0, 2, 4):
        f = m.Fixture(rank)
        for edge in (0, 1):
            gauge = f.L(4+edge, t + s + X[0]*X[1])
            # Independent odd and even source positions. The gauge is a
            # literal row, with the same direction as one of the outer rows.
            S = (a*b*gauge + c*(X[0]+X[2]) + d*((t+1)*X[1]+X[3])
                 + c*d*(1+t*s) + a*b*c*X[0])
            T = S.exp()
            equal("formal exponential inverse", T*(-S).exp(), ONE)
            for k in (0, 3, 4+edge):
                for p, P in [(0, 1+X[0]*X[2]), (1, X[2]+t*X[0])]:
                    parity = (p + int(k < 4)) % 2
                    R = f.L(k, P)
                    hit = physical(f, k, P, p, T)
                    H = physical(f, k, P, p, S, True)
                    equal("literal minus full generator", hit, R*T - f.L(k, P*T))
                    equal("two-block physical exponential", hit, H*T)
                    cross += bool(H - physical(f, k, P, p, S))
                    if k == 4+edge:
                        same_face += bool(P*(gauge.link(edge)))
                    O = X[3] if parity else t + X[1]*X[2]
                    E = t*X[1] if parity else s*X[0]*X[3]
                    scalar = ZERO if parity else m.const(-2)
                    lam = (c*X[2] + a*b)*O
                    lamO, lamE = c*d*O, a*b*E
                    Y = (1+t*s)*(X[1]*X[2]+s) + X[0] + s*X[3]
                    direct = (R*T - hit)*Y
                    weak = physical(f, k, P, p, T*Y) - hit*Y
                    equal("weak contact on full output", f.omega(direct - weak).average(), ZERO)
                    output += bool(f.omega(direct).average())
                    equal("root equation before averaging",
                          emit(18, parity, (R+lam)*T*Y), direct + (H+lam)*T*Y)
                    equal("secondary equation and both subtraction signs",
                          (O+R+E+scalar)*T*Y,
                          (O+lamO)*T*Y + scalar*T*Y + direct + (E+lamE)*T*Y +
                          (H-lamO-lamE)*T*Y)
    check("nonzero two-block corrections", cross > 0)
    check("nonzero repeated force derivatives", same_face > 0)
    check("nonzero action on output", output > 0)


def subsets(indices, nonempty=True):
    for n in range(int(nonempty), len(indices)+1):
        yield from combinations(indices, n)


def signs_and_recursion():
    # Check the recursion via two independent calculations. One expands the
    # original exponential with sources and extracts the single coefficient.
    # The other only processes incident sublists in scalar field order.
    for par in product((0, 1), repeat=5):
        head, tail = 0, (1, 2, 3, 4)
        sources, high = {}, 6
        for i, p in enumerate(par):
            sources[i] = atom(high) if p else atom(high)*atom(high+1)
            high += 2 if not p else 1

        def src(J):
            return prod((sources[i] for i in J), start=ONE)

        def odd(J):
            return sum(par[i] for i in J)

        def eps(A, I):
            return (-1)**sum(par[i]*par[j] for i in I if i not in A for j in A if i < j)

        def rest(A, I):
            return tuple(i for i in I if i not in A)

        def one(J, seed):
            q = sum((i+2)**2 for i in J)+seed
            x, y = atom(q % 6), atom((q+1) % 6)
            return x + (q % 3 - 1)*y if odd(J) % 2 else (q % 5 - 2)*ONE+x*y

        def coefficient(value, J):
            # Sources are appended on the left in increasing index order.
            # Strip via genuine left contraction then drop nonempty leftovers.
            bitmask = next(iter(src(J).data))[0]
            for i in range(6, high):
                if bitmask & (1 << i):
                    value = value.delete(i)
            return (-1)**(odd(J)*(odd(J)-1)//2)*m.Poly({
                k: v for k, v in value.data.items() if k[0] < 64
            })

        def encode(J, value):
            # The coefficient table above is in FIELD order. Convert it back
            # to SOURCE order for each precomputed block of the exponent.
            return (-1)**(odd(J)*(odd(J)-1)//2) * src(J) * value

        if par[0] and par[1]:
            pair = (0, 1)
            equal("two odd labels, encoded", coefficient(encode(pair, ONE), pair), ONE)
            equal("negative control, unconverted", coefficient(src(pair), pair), -ONE)
        S = sum((encode(J, one(J, 2)) for J in subsets(tail)), ZERO)
        K0 = {A: one((head,)+A, 3) for A in subsets(tail)}
        start = sum((encode((head,)+A, v) for A, v in K0.items()), ZERO)*S.exp()
        records = {}
        for A in subsets(tail):
            KA = K0[A]
            for B in subsets(A):
                if A == B:
                    continue
                U = rest(B, A)
                KA += eps(B, A)*records[B]["out"][U]
            # O, D, E model (9), with an arbitrary solution of the exact split.
            label = (head,)+A
            O, D = one(label, 7), one(label, 11)
            scalar = ZERO if odd(label) % 2 else m.const(1)
            E = KA - O - D - scalar
            out, plus, minus, hit = {}, {}, {}, {}
            for U in subsets(rest(A, tail)):
                plus[U] = one(label+U, 13+len(A))
                minus[U] = one(label+U, 19+len(A))
                hit[U] = one(label+U, 29+len(A))
                out[U] = hit[U] - plus[U] - minus[U]
            records[A] = dict(out=out, O=O, D=D, E=E, scalar=scalar, plus=plus,
                              minus=minus, hit=hit)
        T = S.exp()
        products = {J: coefficient(T, J) for J in subsets(tail, False)}
        for I in subsets(tail):
            first, final = ZERO, ZERO
            for A in subsets(I):
                r = records[A]
                U = rest(A, I)
                first += eps(A, I)*K0[A]*products[U]
                resolved = (r["O"]+r["D"]+r["E"]+r["scalar"])*products[U]
                for B in subsets(U):
                    resolved += eps(B, U)*(r["plus"][B]+r["minus"][B]-r["hit"][B])*products[rest(B, U)]
                    J = tuple(sorted(A+B))
                    check("nested signs", eps(A, I)*eps(B, U) == eps(J, I)*eps(A, J))
                final += eps(A, I)*resolved
            original = coefficient(start, (head,)+I)
            equal("direct polarized signs", first, original)
            equal("all contact forests", final, original)


def ratio_jets():
    """Differentiate one weight times products of arbitrary log derivatives.

    The derivative on a log derivative is computed by power-series division.
    Independently compare with a formal quotient-rule differentiation in the
    variables w, w', w'', ... at the given point.
    """
    for base in (2, 3, 7):
        w = [Fraction(base)] + [Fraction((-1)**j*(base+j)**2) for j in range(1, 12)]
        g = []  # ordinary Taylor coefficients of w'/w
        for n in range(10):
            g.append((w[n+1]/factorial(n) -
                      sum(w[j]/factorial(j)*g[n-j] for j in range(1, n+1)))/w[0])
        for k in range(1, 5):
            for multiplicity in range(1, 5):
                # Start from w^(1-r)*(w')^r on a common face, and compare
                # every derivative against direct multiplication of series.
                poly = {(1-multiplicity,)+(1,)*multiplicity: 1}
                coeff = [w[i]/factorial(i) for i in range(6)]
                for _ in range(multiplicity):
                    coeff = [sum(coeff[j]*g[i-j] for j in range(i+1)) for i in range(6)]
                for _ in range(k):
                    nxt = Counter()
                    for (power, *derivs), c in poly.items():
                        if power:
                            nxt[(power-1,)+tuple(sorted([1]+derivs))] += power*c
                        for i, order in enumerate(derivs):
                            increased = derivs[:i]+[order+1]+derivs[i+1:]
                            nxt[(power,)+tuple(sorted(increased))] += c
                    poly = nxt
                actual = Fraction(0)
                for (power, *derivs), c in poly.items():
                    check("one face density", power + len(derivs) == 1)
                    check("total derivative order", sum(derivs) == k+multiplicity)
                    actual += c*w[0]**power*prod(w[j] for j in derivs)
                check("same-face quotient vs. power series", actual == factorial(k)*coeff[k])


def detectors():
    """Connected subtraction, non-orthogonal finite detectors and relative jets."""
    for dimension in range(1, 6):
        for order in range(5):
            jets = [(a, b) for a in range(order+1) for b in range(order+1-a)]
            for index, (a, b) in enumerate(jets):
                # Direct differentiation of x^a y^b/(a! b!) at the origin.
                q = Fraction(1, factorial(a)*factorial(b))
                for i, j in jets:
                    v = q*factorial(a)*factorial(b) if (i, j) == (a, b) else Fraction(0)
                    check("isolated jet", v == int((i, j) == (a, b)))
                for scale in (2, 8, 32):
                    c = [Fraction((j+1)*(-1)**j, scale**(index % 3))
                         for j in range(dimension)]
                    scalar = Fraction(index+2, scale)
                    mean = [Fraction(j-2, j+2) for j in range(dimension)]
                    f0 = scalar + sum(x*y for x, y in zip(c, mean))
                    # The connected reading matrix has unit diagonal and a
                    # nonzero lower triangle. Raw probes include the scalar.
                    readings = []
                    for i in range(dimension):
                        mu = Fraction((-1)**i*(i+1), scale+1)
                        total = scalar*mu
                        for j in range(dimension):
                            total += c[j]*(mean[j]*mu + (i-j+1 if i >= j else 0))
                        readings.append(total - mu*f0)
                    recovered = []
                    for i in range(dimension):
                        recovered.append(readings[i] - sum((i-j+1)*recovered[j] for j in range(i)))
                    check("field vector", c == recovered)
                    check("numerical coefficient",
                          f0 - sum(x*y for x, y in zip(recovered, mean)) == scalar)


if __name__ == "__main__":
    identity_checks()
    signs_and_recursion()
    ratio_jets()
    detectors()
    for key, count in counts.items():
        print(f"{key}: {count}")
    print("PASS", sum(counts.values()), "finite checks")
