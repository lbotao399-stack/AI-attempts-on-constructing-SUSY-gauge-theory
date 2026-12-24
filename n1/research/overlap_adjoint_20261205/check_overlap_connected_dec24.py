"""Exact finite controls for #305 conditional logarithms and amputation.

Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use the Dec 7 rational complex exterior primitives from the same checkout.
Finite tests of signs, tensors and scale accounting only.
"""
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product, permutations
from math import comb, factorial, prod
from pathlib import Path

import sympy as sp

spec = spec_from_file_location(
    "legendre", Path(__file__).with_name("check_full_source_legendre_axial_dec07.py"))
ext = module_from_spec(spec)
spec.loader.exec_module(ext)
counts = Counter()


def check(name, condition):
    if not condition:
        raise AssertionError((name, counts[name]))
    counts[name] += 1


def add(*args):
    return ext.add(*args)


def scale(poly, t):
    return ext.scale(poly, t)


def sub(poly, images):
    return ext.substitute(poly, images)


def mul(left, right):
    return ext.multiply(left, right)


def grad(poly, n):
    return [ext.derivative(poly, i) for i in range(n)]


def action(columns, images):
    return [sub(p, images) for p in columns]


def minus(x, y):
    return [add(a, scale(b, -1)) for a, b in zip(x, y, strict=True)]


def plus(x, y):
    return [add(a, b) for a, b in zip(x, y, strict=True)]


def form(matrix, x, y=None):
    return ext.bilinear(x, matrix, x if y is None else y)


def quadratic(matrix, x):
    return scale(form(matrix, x), Q(1, 2))


def via_matrix(matrix, x):
    return ext.matrix_apply(matrix, x)


def part(p, degree):
    return {s: v for s, v in p.items() if s.bit_count() == degree}


def powers(p, n):
    out = [ext.scalar(1)]
    for _ in range(n // 2):
        out.append(mul(p, out[-1]))
    return out


def inverse(p, n):
    check("unit body", p.get(0) == ext.ONE)
    return add(*powers(add(ext.scalar(1), scale(p, -1)), n))


def columns_and_rates():
    # A nested forest with noncommuting, orientation-preserving color paths.
    # An index tuple is the list of signed input columns, in output row order.
    def compose(f, g):
        return tuple((1 if i > 0 else -1)*g[abs(i)-1] for i in f)

    def transpose(f):
        return tuple(next((k+1)*(1 if i > 0 else -1) for k, i in enumerate(f)
                          if abs(i) == j) for j in (1, 2, 3))

    rotations = []
    for axes in permutations((1, 2, 3)):
        parity = sum(a > b for j, b in enumerate(axes) for a in axes[:j])
        for signs in product((1, -1), repeat=3):
            if prod(signs) == (-1)**parity:
                rotations.append(tuple(a*b for a, b in zip(axes, signs, strict=True)))
    check("color group", len(rotations) == 24)
    check("centered unmatched root", sum((sp.Matrix(3, 3, lambda i, j:
          (1 if f[i] > 0 else -1)*int(abs(f[i]) == j+1)) for f in rotations),
          sp.zeros(3)) == sp.zeros(3))
    top = rotations[7]
    different = 0
    for idx, x in enumerate(product(range(9), repeat=4)):
        y = tuple(t//3 for t in x)
        j = sum(t*3**k for k, t in enumerate(y))
        parent = rotations[(5*j+1) % 24]
        child = rotations[(7*idx+3*j+2) % 24]
        direct = compose(top, compose(parent, child))
        relative = compose(compose(top, parent), compose(child, transpose(direct)))
        check("framed nested path", relative == (1, 2, 3))
        if compose(child, parent) != compose(parent, child):
            different += 1
    check("order matters", 0 < different < 9**4)
    for gap in range(1, 13):
        check("same corner overlap", Q(3**(4*5), 3**(2*5+2*(5+gap))) == Q(1, 9**gap))
    for j in range(20):
        for r in range(j+1):
            weight2 = Q(1, 3**(4*(j-r))*(j+1))
            check("aligned budget", weight2*3**(4*(j-r)) == Q(1, j+1))
            check("aligned site", weight2/3**(4*r) == Q(1, 3**(4*j)*(j+1)))
    for p in range(2, 130):
        check("derivative interpolation", Q(1, 16*(4*p-1)) > Q(1, 128*p))
        check("tower product", Q(1, 128*8*p) > Q(1, 4096*p))
        check("conditional Holder", Q(2*p, 4*p)+Q(1, 2) == 1)
    for d in range(1, 101):
        check("pair factorial", factorial(2*d) >= factorial(d)*d**d)
        check("positive compositions", sum(comb(d-1, n) for n in range(d)) == 2**(d-1))
        check("ordered derivative", Q(comb(2*d, 2), factorial(2*d)) ==
              Q(1, 2*factorial(2*d-2)))
    # Many different frozen clover profiles, same data on all copies.
    data = sp.Matrix(32, 4, lambda i, j: (i+2)**j)
    copies = [sp.Matrix(4, 6, lambda i, j: (3*i+7*j+z)**3 % 17)
              for z in (1, 4, 11)]
    reading = data*sp.Matrix.hstack(*copies)
    check("shared frozen data", reading.rank() == 4)
    bad = sp.Matrix.hstack(*(sp.Matrix(32, 4, lambda i, j: (i+2)**(j+k))*t
                             for k, t in zip((0, 4, 8), copies, strict=True)))
    check("copy-dependent data rejected", bad.rank() > reading.rank())
    check("physical range", Q(1, 4)+Q(1, 2) < 1)


def marked_copies():
    # 6 ordered slots, 3 repeated pair labels via distinct integer marks.
    n = 6
    x = [ext.basis(i) for i in range(n)]
    mark_values = (2, -1, 3)
    rows = [
        [(0, 1, 0, 1), (2, 3, 0, -2), (4, 5, 1, 4), (1, 3, 2, 1)],
        [(0, 3, 1, 2), (1, 4, 0, 3), (2, 5, 2, 1), (3, 5, 1, -2)],
        [(0, 2, 0, 4), (1, 5, 2, -3), (3, 4, 2, 1), (0, 4, 0, 1)],
    ]
    pairs = [add(*(scale(mul(x[i], x[j]), mark_values[k]*c) for i, j, k, c in r))
             for r in rows]
    laws = ((Q(1, 7), Q(2, 7), Q(4, 7)), (Q(1, 3),)*3)
    for law in laws:
        mixture = add(*(scale(ext.exp_nilpotent(a, n), p)
                        for a, p in zip(pairs, law, strict=True)))
        excess = add(mixture, ext.scalar(-1))
        for q in range(1, 4):
            direct = powers(excess, n)[q]
            result = {}
            # Inclusion-exclusion forces every copy to be used in the
            # exponential of the sum, with signs and repeated labels intact.
            for choice in product(range(3), repeat=q):
                for mask in range(1 << q):
                    exponent = add(*(pairs[j] for k, j in enumerate(choice)
                                     if mask & (1 << k)))
                    weight = (-1)**(q-mask.bit_count())*prod(law[j] for j in choice)
                    result = add(result, scale(ext.exp_nilpotent(exponent, n), weight))
            for s in range(1 << n):
                check("independent copies", direct.get(s) == result.get(s))
            if q == 2:
                wrong = add(*(scale(powers(add(ext.exp_nilpotent(a, n),
                                               ext.scalar(-1)), n)[q], p)
                              for a, p in zip(pairs, law, strict=True)))
                check("same copy rejected", wrong != direct)
        check("marked reciprocal", mul(mixture, inverse(mixture, n)) == ext.scalar(1))
        check("marked log", ext.exp_nilpotent(ext.log_unit(mixture, n), n) == mixture)

def interpolation():
    n = 4
    x = [ext.basis(i) for i in range(n)]
    a, b = mul(x[0], x[1]), mul(x[2], x[3])
    leaves = [ext.exp_nilpotent(p, n) for p in (b, scale(a, 4), scale(b, -1), {})]
    mean = scale(add(*leaves), Q(1, 4))
    check("two endpoints", mean == ext.exp_nilpotent(a, n))
    midpoint = scale(add(leaves[0], mean), Q(1, 2))

    def norm(p):
        return sum(abs(v[0]) for v in inverse(p, n).values())
    check("segment inverse", norm(mean) == norm(leaves[0]) == 2 and
          norm(midpoint) == Q(5, 2))
    for f in (inverse, ext.log_unit):
        derivative = inverse(mean, n)
        if f is inverse:
            derivative = scale(mul(derivative, derivative), -1)
        residuals, changes = [], []
        for p in leaves:
            delta = add(p, scale(mean, -1))
            change = add(f(p, n), scale(f(mean, n), -1))
            remainder = add(change, scale(mul(derivative, delta), -1))
            curvature = powers(inverse(mean, n), 4)[2]
            if f is inverse:
                curvature = mul(curvature, inverse(mean, n))
            else:
                curvature = scale(curvature, -Q(1, 2))
            check("exact Taylor", remainder == mul(curvature, mul(delta, delta)))
            changes.append(change)
            residuals.append(remainder)
        check("drift", add(*changes) == add(*residuals))


def contact_matrices():
    # Each column is the normalized constant mode on one nested cell.
    # Every gap in this fixture has even ternary depth for rational square roots.
    for depths in ((2,), (2, 4), (2, 6), (4, 6, 10), (2, 4, 6, 8, 10)):
        r = len(depths)
        widths = [3**k for k in depths]
        f = sp.eye(r)
        for k in range(1, r):
            f[k, k-1] = -sp.Rational(1, 3**((depths[k]-depths[k-1])//2))
        lifts = sp.Matrix([sp.Rational(1, 3**(k//2)) for k in depths])
        b = sp.Matrix(r, r, lambda i, j:
                      sp.Rational(min(widths[i], widths[j])-1, 2)*lifts[i]*lifts[j])
        s = b+lifts*lifts.T
        gaps = [widths[0]] + [widths[i]//widths[i-1] for i in range(1, r)]
        births = sp.diag(*(sp.Rational(k-1, 2*k) for k in gaps))
        check("intervening births", f*b*f.T == births)
        check("contact lift", f*lifts == sp.eye(r)[:, 0]*lifts[0])
        births[0, 0] += 1/sp.Integer(widths[0])
        check("full contact", f*s*f.T == births)
        check("inverse contact", s.inv() == f.T*births.inv()*f)
        check("dual support", all(row == 0 for row in (s.inv()*lifts)[1:]))
        check("axial propagation", all((f.inv()[i, 0]**2)*widths[i] == widths[0]
                                       for i in range(r)))
        for i, j in product(range(r), repeat=2):
            check("noise powers", b[i, j]/(lifts[i]*lifts[j]) ==
                  sp.Rational(min(widths[i], widths[j])-1, 2))
        if r > 1:
            wrong = s.copy()
            wrong[0, 1] = wrong[1, 0] = 0
            check("independent levels rejected", f*wrong*f.T != births)


def paired_equation():
    # The lost quartet would be invisible in the normalized two-source matrix.
    c = sp.diag(*([sp.Matrix([[0, 1], [-1, 0]])]*2))
    n = 8
    x = [ext.basis(i) for i in range(n)]
    xi, eta = x[:4], x[4:]
    mixed = form(c.inv(), xi, eta)
    for h in (1, 9):
        a = sp.Rational(1, 144)
        noise = scale(form(c.inv(), eta), a*(h-1)/4)
        for m in (sp.Integer(0), sp.Rational(1, 36), sp.Rational(2, 3)):
            total = {}
            without_quartet = {}
            for eigen, factor in ((1, 3), (m, 2)):
                raw = ext.full_source(c*eigen)
                dilated = sub(raw, [scale(p, sp.sqrt(a)) for p in eta])
                piece = scale(mul(dilated, ext.exp_nilpotent(noise, n)), factor)
                total = add(total, piece)
                if eigen == 1:
                    without_quartet = total
                if eigen == 0:
                    check("quartet retained", piece == {240: ext.q(2*a**2)})
                # Independent direct source completion using lambda's ordered minors.
                fine = plus([scale(z, eigen/sp.sqrt(a)) for z in xi],
                            [scale(z, sp.sqrt(a)) for z in eta])
                correction = add(noise, scale(form(c.inv(), xi), -eigen/(2*a)))
                actual = scale(mul(sub(raw, fine), ext.exp_nilpotent(correction, n)), factor)
                check("equation completion", actual == mul(ext.exp_nilpotent(mixed, n), piece))
            ordinary = ext.log_unit(scale(total, ext.invq(total[0])), n)
            if not m:
                missing = ext.log_unit(scale(without_quartet, ext.invq(without_quartet[0])), n)
                check("quartet survives log", part(ordinary, 2) == part(missing, 2) and
                      part(ordinary, 4) != part(missing, 4))
            w = add(mixed, ordinary)
            forward = grad(w, n)
            ordinary_inverse = via_matrix(c, xi)
            partial = action(grad(ordinary, n)[4:], xi+ordinary_inverse)
            backward = via_matrix(c, minus(eta, partial))+ordinary_inverse
            check("equation right inverse", action(forward, backward) == x)
            check("equation left inverse", action(backward, forward) == x)
            vertex = add(sub(ordinary, xi+ordinary_inverse),
                         scale(form(sp.eye(4), ordinary_inverse, eta), -1))
            check("equation gradient", grad(vertex, n) == backward)
            check("equation vertex", vertex ==
                  add(sub(w, backward), scale(form(sp.eye(n), backward, x), -1)))

def full_vertex(m, tilt):
    """Two nested normalized modes with skipped levels and nontrivial defect."""
    n = 8
    x = [ext.basis(i) for i in range(n)]
    eye = sp.eye(4)
    c = sp.diag(*([sp.Matrix([[0, 1], [-1, 0]])]*2))
    chi = sp.diag(1, 1, -1, -1)
    swap = sp.zeros(4)
    for k in range(2):
        swap[k, k+2] = swap[k+2, k] = 1
    rotation = sp.I*sp.diag(chi, chi)
    f = sp.eye(n)
    f[4:, :4] = -eye/3
    # h=9, h'=81. First contact includes 1/9, second is independent noise.
    contact = sp.diag(5*c.inv()/9, 4*c.inv()/9)
    j = f.inv()*contact*f.inv().T
    weights, matrices = [], []
    for u, w in ((1, 2), (2, tilt), (4, 5)):
        d = (eye+sp.I*u*swap).inv()
        check("circle", d+d.H == 2*d.H*d and d.T*c == c*d and d.H == chi*d*chi)
        dm = m*eye+(1-m)*d
        p = ext.pfaffian(c*dm)
        check("massive orientation", p.is_positive and p**2 == dm.det())
        weights.append(w*p)
        raw = sp.diag((4*eye+dm.inv())*c.inv()/9, 4*c.inv()/9)
        matrix = f.inv()*raw*f.inv().T
        check("nested fine lift", matrix-j ==
              sp.kronecker_product(sp.Matrix([sp.Rational(1, 3), sp.Rational(1, 9)]) *
                                   sp.Matrix([[sp.Rational(1, 3), sp.Rational(1, 9)]]),
                                   (dm.inv()-eye)*c.inv()))
        matrices.append(matrix)
    norm = sum(weights)
    h = add(*(scale(ext.exp_nilpotent(quadratic(t, x), n), w/norm)
              for t, w in zip(matrices, weights, strict=True)))
    w = ext.log_unit(h, n)
    hessian = sum((v*t for v, t in zip(weights, matrices, strict=True)), sp.zeros(n))/norm
    check("hessian", quadratic(hessian, x) == part(w, 2))
    check("connected quartic", part(w, 4) and any(k >= 16 for k in part(w, 4)))
    forward = grad(w, n)
    nonlinear = minus(forward, via_matrix(hessian, x))
    backward = via_matrix(hessian.inv(), x)
    for _ in range(n//2):
        backward = via_matrix(hessian.inv(), minus(x, action(nonlinear, backward)))
    check("right inverse", action(forward, backward) == x)
    check("left inverse", action(backward, forward) == x)
    gamma = add(sub(w, backward), scale(form(sp.eye(n), backward, x), -1))
    check("vertex gradient", grad(gamma, n) == backward)
    starred = via_matrix(j.inv(), x)
    diff = minus(backward, starred)
    remainder = add(sub(add(w, scale(quadratic(j, x), -1)), backward),
                    quadratic(j, diff))
    check("exact vertex error", gamma == add(quadratic(j.inv(), x), remainder))
    check("first-level support", remainder and all(s < 16 for s in remainder))
    check("later links linear", not any(diff[4:]))
    rsrc = via_matrix(rotation.T, x)
    defect = add(sub(w, rsrc), scale(w, -1), form(j, x))
    check("actual defect", bool(defect) == bool(m))
    derivative = grad(defect, n)
    check("Euler", form(sp.eye(n), x, derivative) ==
          {s: ext.mulq(ext.q(s.bit_count()), v) for s, v in defect.items()})
    y = action(forward, via_matrix(rotation.T, backward))
    correction = action(derivative, backward)
    check("axial map", via_matrix(rotation, y) ==
          plus(minus(x, via_matrix(2*j, backward)), correction))
    check("axial vertex", sub(gamma, y) ==
          add(gamma, form(j, backward), sub(defect, backward),
              scale(form(sp.eye(n), backward, correction), -1)))
    check("axial square", action(y, y) == [scale(z, -1) for z in x])
    check("axial fourth power", action(action(y, y), action(y, y)) == x)
    z = minus(y, via_matrix(rotation, x))
    check("output propagation", not any(via_matrix(f, z)[4:]))
    if m:
        check("later output nonzero", any(z[4:]))
    # Physical arguments with a=1/729 so both square roots are rational.
    dilate = sp.diag(9*eye, 3*eye)
    physical = via_matrix(dilate, x)
    check("physical derivative", grad(sub(gamma, physical), n) ==
          via_matrix(dilate.T, action(backward, physical)))
    check("joint physical contact",
          sub(quadratic(j.inv(), x), physical) == quadratic(dilate.T*j.inv()*dilate, x))


if __name__ == "__main__":
    columns_and_rates()
    marked_copies()
    interpolation()
    contact_matrices()
    paired_equation()
    for mass, factor in ((0, 3), (sp.Rational(1, 27), 3),
                         (sp.Rational(1, 243), 3+sp.I)):
        full_vertex(mass, factor)
    print(dict(sorted(counts.items())))
    print("PASS", sum(counts.values()), "finite checks")
