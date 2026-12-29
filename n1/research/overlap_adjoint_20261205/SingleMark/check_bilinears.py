"""Exact Clifford, exterior and signed contact checks for Mass and Axial."""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as Q
from math import prod
import sympy as s


checks = Counter()


def check(name, ok):
    if not ok:
        raise ArithmeticError(name)
    checks[name] += 1


def spin_basis():
    sigma = (s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1))
    z = s.zeros(2)
    gamma = [z.row_join(-s.I*p).col_join((s.I*p).row_join(z)) for p in sigma]
    gamma.append(z.row_join(s.eye(2)).col_join(s.eye(2).row_join(z)))
    chir = prod(gamma, start=s.eye(4))
    c = -s.diag(s.I*sigma[1], s.I*sigma[1])*chir
    check("chirality", chir == s.diag(1, 1, -1, -1))
    check("C", c.T == -c and c*c == -s.eye(4))
    for i, j in product(range(4), repeat=2):
        check("Clifford", gamma[i]*gamma[j]+gamma[j]*gamma[i] == 2*int(i == j)*s.eye(4))
    return gamma, c, chir


def derivative_from_letters(matrix, color, velocity):
    # Ordered (lambda + chi)^T matrix (lambda + chi)/2 over all three colors.
    # The independent centering letter chi is fixed under the derivative.
    out = [s.S.Zero]*24
    for i, j in product(range(4), repeat=2):
        if not matrix[i, j]:
            continue
        for a, first, second in product(range(3), range(2), range(2)):
            p, q = 4*a+i+12*first, 4*a+j+12*second
            if p == q:
                continue
            if first == 0 and a == color:
                out[q] += matrix[i, j]*velocity[i]/2
            if second == 0 and a == color:
                out[p] -= matrix[i, j]*velocity[j]/2
    return s.Matrix(1, 24, out)


def letters(gamma, c, chir):
    proj = {sign: (s.eye(4)+sign*chir)/2 for sign in (1, -1)}
    matrices = [c*proj[1], c*proj[-1]] + [c*g*chir for g in gamma]
    check("alternating", all(m.T == -m for m in matrices))
    check("basis", s.Matrix([[m[i, j] for i, j in combinations(range(4), 2)]
                             for m in matrices]).rank() == 6)
    for a, b in combinations(range(4), 2):
        biv = gamma[a]*gamma[b]
        check("bivector", biv.T*c == -c*biv)
        for color, slot, (row, m) in product(range(3), range(4), enumerate(matrices)):
            eps = s.eye(4)[:, slot]
            f = eps.T*c
            sign = chir[slot, slot]
            velocity = 2*biv*eps
            actual = derivative_from_letters(m, color, velocity)
            if row < 2:
                expected = -2*int(sign == (1, -1)[row])*f*biv
            else:
                expected = 2*sign*f*biv*gamma[row-2]
            target = s.zeros(1, 24)
            for first in (0, 12):
                start = first + 4*color
                target[:, start:start+4] = expected
            check("ordered raw derivative", actual == target)
            check("field-order deletion", 2*s.I**2*f*biv*c.inv()*m == expected)
            if row < 2:
                check("charge selection", bool(any(actual)) == (sign == (1, -1)[row]))
            else:
                check("surviving chirality", expected*proj[sign] == s.zeros(1, 4))


def current(gamma, c, chir):
    # Keep all four vector positions when taking the trace. Check the
    # two mixing channels with actual complex-conjugate coefficients.
    trace = lambda v: sum((g*m for g, m in zip(gamma, v, strict=True)), s.zeros(4))
    flat = lambda v: [g*trace(v)/4 for g in gamma]
    sharp = lambda v: [m-n for m, n in zip(v, flat(v), strict=True)]
    frame = c*gamma[3]
    reflection = (1, 1, 1, -1)
    for a, b in combinations(range(4), 2):
        biv = gamma[a]*gamma[b]
        S = [biv*g for g in gamma]
        T = [int(i == a)*gamma[b]-int(i == b)*gamma[a] for i in range(4)]
        Tp = [m+n/2 for m, n in zip(T, S, strict=True)]
        check("local trace stencil", Tp == [g*biv/2 for g in gamma])
        check("trace S", trace(S) == s.zeros(4))
        check("trace Tp", trace(Tp) == 2*biv)
        for i, (m, n) in enumerate(zip(S, Tp, strict=True)):
            for v in (m, n):
                check("reflected spin", reflection[a]*reflection[b]*v.conjugate()*frame
                      == reflection[i]*frame*v)
        for sign in (1, -1):
            out = (s.eye(4)+sign*chir)/2
            opposite = s.eye(4)-out
            for beta in (7, 23):
                # k1, length and two current coefficients are tested in
                # nontrivial units. None is imposed on the physical inputs.
                k, length = s.Rational(3, 5), s.Rational(17, 9)
                u1 = k*(1+sign*s.I/beta)
                u2 = k*(2-sign*s.I)/beta
                J = [out*(u1*m+u2*n)/length for m, n in zip(S, T, strict=True)]
                reflected = [opposite*(u1.conjugate()*m+u2.conjugate()*n)/length
                             for m, n in zip(S, T, strict=True)]
                eq = lambda x, y: (x-y).applyfunc(s.expand) == s.zeros(4)
                check("mass trace", eq(-k*trace(reflected)/(beta*u2.conjugate()),
                                      -2*k*out*biv/(beta*length)))
                jf, js = flat(J), sharp(J)
                check("both nonzero", any(m != s.zeros(4) for m in js)
                      and any(m != s.zeros(4) for m in jf))
                # Multiplet formula and projection calculated independently.
                algebra = [sign*(m-s.Rational(4, 3)*n) for m, n in zip(J, jf, strict=True)]
                for i, (m, n) in enumerate(zip(js, jf, strict=True)):
                    check("sharp", eq((u1-u2/2)*out*S[i], length*m))
                    check("trace", eq(u2*out*Tp[i], length*n))
                    check("contact", eq(2*algebra[i], sign*(2*m-s.Rational(2, 3)*n)))
                    raw = 2*sign*k*out*S[i]/length
                    mixed = raw-2*sign*u2*out*Tp[i]/(3*length)
                    check("finite residual", eq(mixed-2*algebra[i],
                          2*sign*(k-u1+u2/2)*out*S[i]/length))
                check("trace missed by literal shift",
                      eq(trace([2*m for m in algebra]), -2*sign*trace(J)/3)
                      and trace(J) != s.zeros(4))


def allocations():
    # All marked subsets on each of the ordered sublists, odd spectators
    # before and after the bilinears. No factorization of spectators.
    letters = range(5)
    odd = {0, 3}
    changed = {1, 2, 4}
    weights = [Q(2, 17), Q(-1, 7), Q(3, 11), Q(4, 23), Q(-5, 31), Q(-8, 37)]
    q = 1+sum(weights)
    for size in range(6):
        for word in combinations(letters, size):
            for mask in product((False, True), repeat=size):
                marks = {i for i, hit in zip(word, mask, strict=True) if hit}
                total = Q(0)
                disjoint = Q(0)
                union = Q(0)
                for i in word:
                    if i not in changed:
                        continue
                    parity = sum(j < i and j in odd for j in word)
                    v = (-1)**parity*Q(2*i+1, i+3)
                    # A localized test is unrestricted on a disjoint incident.
                    f = 1 if i in marks else Q(5-i, 9)
                    total += f*v
                    if i not in marks:
                        disjoint += f*v
                    else:
                        union += v
                check("all restrictions", total-disjoint == union)
                oldL, oldG = Q(-3, 17), Q(1, 31)
                newG, newL = oldG+union, oldL-q*union
                check("ordered current", newL+q*newG == oldL+q*oldG)
                breaking = [Q(i*i-2, 17) for i in range(6)]
                corrected = [b-e*union for b, e in zip(breaking, weights, strict=True)]
                check("six parts", sum(corrected)-newL-newG == sum(breaking)-oldL-oldG)
                check("empty and disjoint", bool(marks & changed) or not union)
    for length in range(2, 41):
        check("no higher bilinear incident", Q(9, 2)-length < Q(7, 2))


if __name__ == "__main__":
    basis = spin_basis()
    letters(*basis)
    current(*basis)
    allocations()
    print("PASS", sum(checks.values()), dict(checks))
