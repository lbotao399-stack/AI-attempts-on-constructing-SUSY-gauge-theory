#!/usr/bin/env python3
"""Exact checks for complete_ward_remainder.md.

All numerical algebra uses Fraction or SymPy exact arithmetic.  The
probability and saturation inputs remain analytic theorems; finite
fixtures do not replace their proofs. Quaternion convention:
U=q0 I-i sum(qj sigma_j), so exp(+i u sigma/2) has tangent -u/2.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
ORIGIN = (0, 0, 0, 0)
ZERO = (F(0),) * 4
ONE = (F(1), F(0), F(0), F(0))
PLANES = tuple(itertools.combinations(range(4), 2))
TRIPLES = tuple(itertools.combinations(range(4), 3))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c*x for x in a)


def conjugate(a):
    return (a[0], -a[1], -a[2], -a[3])


def multiply(a, b):
    s, x, y, z = a
    t, u, v, w = b
    return (s*t-x*u-y*v-z*w,
            s*u+x*t+y*w-z*v,
            s*v-x*w+y*t+z*u,
            s*w+x*v-y*u+z*t)


def product(values):
    result = ONE
    for v in values:
        result = multiply(result, v)
    return result


def stereographic(seed):
    a, b, c = (seed % 3+1, (seed//3) % 3+1, (seed//9) % 3+1)
    n = a*a+b*b+c*c
    return (F(1-n, 1+n), F(2*a, 1+n), F(2*b, 1+n), F(2*c, 1+n))


def move(x, direction):
    y = list(x)
    y[abs(direction)-1] += 1 if direction > 0 else -1
    return tuple(y)


def walk(x, directions):
    result = []
    for direction in directions:
        y = move(x, direction)
        result.append(((x if direction > 0 else y, abs(direction)-1),
                       1 if direction > 0 else -1))
        x = y
    return tuple(result)


def inverse(word):
    return tuple((e, -s) for e, s in reversed(word))


def leaves(mu, nu):
    m, n = mu+1, nu+1
    return ((m, n, -m, -n), (n, -m, -n, m),
            (-m, -n, m, n), (-n, m, n, -m))


def clover_words(x, mu, nu):
    if mu == nu:
        return []
    if mu > nu:
        return [( -c, w) for c, w in clover_words(x, nu, mu)]
    result = []
    for directions in leaves(mu, nu):
        w = walk(x, directions)
        result += [(F(1, 8), w), (F(-1, 8), inverse(w))]
    return result


def transported(words, transport):
    return [(c, transport+w+inverse(transport)) for c, w in words]


def force_words(edge):
    """Full color X_(edge,a) S_W, represented by col(word)^a."""
    x, nu = edge
    result = []
    for mu in range(4):
        if mu == nu:
            continue
        a, b = sorted((mu, nu))
        bases = ((x, move(x, -(b+1))) if nu == a else
                 (move(x, -(a+1)), x))
        for base in bases:
            p = walk(base, (a+1, b+1, -(a+1), -(b+1)))
            matches = [(j, s) for j, (e, s) in enumerate(p) if e == edge]
            assert len(matches) == 1
            j, sign = matches[0]
            # Positive: U B A. Negative: B A U^{-1}; both rooted at x.
            root = p[j:]+p[:j] if sign > 0 else p[j+1:]+p[:j+1]
            result += [(F(sign, 2), root),
                       (F(-sign, 2), inverse(root))]
    assert len(result) == 12
    return result


def site_force_words(x, nu):
    backward = walk(x, (-(nu+1),))
    return [(F(-1, 2)*c, w) for c, w in force_words((x, nu))] + [
        (F(-1, 2)*c, w) for c, w in transported(
            force_words((move(x, -(nu+1)), nu)), backward)]


def append_words(out, scalar, words, gamma_word, fermion_site, seam=1):
    for c, word in words:
        out.append((scalar*c*seam, word, gamma_word, fermion_site))


def all_terms(seams=None):
    """Literal complete B0 terms linear in lambda, before cancellation."""
    if seams is None:
        seams = {(mu, sign): 1 for mu in range(4) for sign in (-1, 1)}
    out = {name: [] for name in ('wilson', 'product', 'bianchi',
                                'clover_divergence', 'force')}
    for mu, nu in PLANES:
        curvature = clover_words(ORIGIN, mu, nu)
        for direction in range(4):
            append_words(out['wilson'], 1, curvature, (mu, nu), ORIGIN)
            for sign in (-1, 1):
                h = walk(ORIGIN, (sign*(direction+1),))
                neighbor = move(ORIGIN, sign*(direction+1))
                # F_x . Ad(h) lambda_neighbor = Ad(h^-1)F_x . lambda_neighbor.
                append_words(out['wilson'], F(-1, 2),
                             transported(curvature, inverse(h)), (mu, nu),
                             neighbor, seams[direction, sign])
                forward = clover_words(neighbor, mu, nu)
                # B0 includes minus R_product, whose sign is sign/2.
                c = F(-sign, 2)
                gamma = (mu, nu, direction)
                append_words(out['product'], c, forward, gamma, neighbor,
                             seams[direction, sign])
                append_words(out['product'], -c, transported(forward, h),
                             gamma, ORIGIN)
                append_words(out['product'], -c,
                             transported(curvature, inverse(h)), gamma,
                             neighbor, seams[direction, sign])
                append_words(out['product'], c, curvature, gamma, ORIGIN)
    for i, j, k in TRIPLES:
        for direction, plane, orientation in ((i, (j, k), 1),
                                               (j, (i, k), -1),
                                               (k, (i, j), 1)):
            for sign in (-1, 1):
                h = walk(ORIGIN, (sign*(direction+1),))
                words = transported(clover_words(move(ORIGIN, sign*(direction+1)),
                                                  *plane), h)
                append_words(out['bianchi'], F(-orientation*sign, 2),
                             words, (i, j, k), ORIGIN)
    for nu in range(4):
        for mu in range(4):
            if mu == nu:
                continue
            for sign in (-1, 1):
                h = walk(ORIGIN, (sign*(mu+1),))
                words = transported(clover_words(move(ORIGIN, sign*(mu+1)),
                                                  mu, nu), h)
                append_words(out['clover_divergence'], F(sign, 2), words,
                             (nu,), ORIGIN)
        append_words(out['force'], -1, site_force_words(ORIGIN, nu),
                     (nu,), ORIGIN)
    return out


def value(word, links):
    return product(links[e] if sign > 0 else conjugate(links[e])
                   for e, sign in word)


def qsum(words, links):
    out = ZERO
    for c, word in words:
        out = add(out, scale(c, value(word, links)))
    return out


def first_stencil(words):
    out = Counter()
    for c, word in words:
        for e, sign in word:
            out[e] -= c*sign  # col exp(+i u.sigma/2) has derivative -u.
    return {e: c for e, c in out.items() if c}


def plus_stencil(out, coefficient, stencil):
    for e, c in stencil.items():
        out[e] += coefficient*c


def forward_curl_stencil(x, mu, nu):
    return {(x, mu): F(1), (move(x, mu+1), nu): F(1),
            (move(x, nu+1), mu): F(-1), (x, nu): F(-1)}


def clover_stencil_formula(x, mu, nu):
    out = Counter()
    for a, b in itertools.product((0, 1), repeat=2):
        y = move(x, -(mu+1)) if a else x
        y = move(y, -(nu+1)) if b else y
        plus_stencil(out, F(-1, 4), forward_curl_stencil(y, mu, nu))
    return {e: c for e, c in out.items() if c}


def force_stencil_formula(x, nu):
    out = Counter()
    for backward_endpoint in (False, True):
        y = move(x, -(nu+1)) if backward_endpoint else x
        for mu in range(4):
            if mu == nu:
                continue
            plus_stencil(out, F(1, 2),
                         forward_curl_stencil(move(y, -(mu+1)), mu, nu))
            plus_stencil(out, F(-1, 2), forward_curl_stencil(y, mu, nu))
    return {e: c for e, c in out.items() if c}


def derivative_plaquette(word, links, edge, color):
    generator = tuple(F(1, 2) if i == color+1 else F(0) for i in range(4))
    factors = [links[e] if sign > 0 else conjugate(links[e]) for e, sign in word]
    out = ZERO
    for j, (e, sign) in enumerate(word):
        if e != edge:
            continue
        replacement = (multiply(generator, links[e]) if sign > 0 else
                       scale(-1, multiply(conjugate(links[e]), generator)))
        out = add(out, product(factors[:j]+[replacement]+factors[j+1:]))
    return out


def direct_force(edge, links, color):
    x, nu = edge
    out = F(0)
    for mu in range(4):
        if mu == nu:
            continue
        a, b = sorted((mu, nu))
        bases = ((x, move(x, -(b+1))) if nu == a else
                 (move(x, -(a+1)), x))
        for base in bases:
            p = walk(base, (a+1, b+1, -(a+1), -(b+1)))
            out -= 4*derivative_plaquette(p, links, edge, color)[0]
    return out


SIGMA = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
         sp.Matrix([[1, 0], [0, -1]])]
GAMMA = [sp.diag(1, 1, -1, -1)]
for sigma in SIGMA:
    GAMMA.append(sp.zeros(2).row_join(sp.I*sigma)
                 .col_join((-sp.I*sigma).row_join(sp.zeros(2))))
CHARGE2 = sp.Matrix([[0, 1], [-1, 0]])
CHARGE = sp.zeros(2).row_join(CHARGE2).col_join(CHARGE2.row_join(sp.zeros(2)))


def gamma_word(indices):
    out = sp.eye(4)
    for i in indices:
        out = out*GAMMA[i]
    return out


def rational(x):
    return sp.Rational(x.numerator, x.denominator)


def color_rotation(q):
    columns = []
    for a in range(3):
        basis = tuple(F(1) if i == a+1 else F(0) for i in range(4))
        v = multiply(multiply(q, basis), conjugate(q))
        columns.append([rational(x) for x in v[1:]])
    return sp.Matrix.hstack(*(sp.Matrix(v) for v in columns))


def color_generator(n):
    x, y, z = n
    return sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])


def word_row(terms, links):
    out = defaultdict(lambda: sp.zeros(4, 12))
    for c, word, gamma, site in terms:
        q = value(word, links)
        out[site] += rational(c)*sp.kronecker_product(
            gamma_word(gamma), sp.Matrix([[rational(2*x) for x in q[1:]]]))
    return dict(out)


def matrix_clover(x, mu, nu, links):
    q = qsum(clover_words(x, mu, nu), links)
    return sp.Matrix([rational(2*x) for x in q[1:]])


def curvature_row(x, links, right_gamma=None):
    out = sp.zeros(4, 12)
    for mu, nu in PLANES:
        gamma = GAMMA[mu]*GAMMA[nu]
        if right_gamma is not None:
            gamma = gamma*right_gamma
        out += sp.kronecker_product(gamma,
                                     matrix_clover(x, mu, nu, links).T)
    return out


def direct_rows(links, seams):
    out = {name: defaultdict(lambda: sp.zeros(4, 12))
           for name in ('wilson', 'product', 'bianchi', 'clover_divergence', 'force')}
    curvature = curvature_row(ORIGIN, links)
    for direction in range(4):
        out['wilson'][ORIGIN] += curvature
        for sign in (-1, 1):
            neighbor = move(ORIGIN, sign*(direction+1))
            h = value(walk(ORIGIN, (sign*(direction+1),)), links)
            r = color_rotation(h)
            rfull = sp.kronecker_product(sp.eye(4), r)
            out['wilson'][neighbor] -= sp.Rational(1, 2)*seams[direction, sign]*curvature*rfull
            delta = sp.zeros(4, 12)
            for mu, nu in PLANES:
                v = r*matrix_clover(neighbor, mu, nu, links)-matrix_clover(ORIGIN, mu, nu, links)
                delta += sp.kronecker_product(GAMMA[mu]*GAMMA[nu]*GAMMA[direction], v.T)
            out['product'][neighbor] -= sp.Rational(sign, 2)*seams[direction, sign]*delta*rfull
            out['product'][ORIGIN] += sp.Rational(sign, 2)*delta
    for i, j, k in TRIPLES:
        v = sp.zeros(3, 1)
        for direction, plane, orientation in ((i, (j, k), 1), (j, (i, k), -1), (k, (i, j), 1)):
            for sign in (-1, 1):
                neighbor = move(ORIGIN, sign*(direction+1))
                h = value(walk(ORIGIN, (sign*(direction+1),)), links)
                v += sp.Rational(orientation*sign, 2)*color_rotation(h)*matrix_clover(neighbor, *plane, links)
        out['bianchi'][ORIGIN] -= sp.kronecker_product(GAMMA[i]*GAMMA[j]*GAMMA[k], v.T)
    for nu in range(4):
        div = sp.zeros(3, 1)
        for mu in range(4):
            if mu == nu:
                continue
            for sign in (-1, 1):
                neighbor = move(ORIGIN, sign*(mu+1))
                h = value(walk(ORIGIN, (sign*(mu+1),)), links)
                div += sp.Rational(sign, 2)*color_rotation(h)*matrix_clover(neighbor, mu, nu, links)
        out['clover_divergence'][ORIGIN] += sp.kronecker_product(GAMMA[nu], div.T)
        backward = move(ORIGIN, -(nu+1))
        h = conjugate(links[(backward, nu)])
        eo = sp.Matrix([rational(direct_force((ORIGIN, nu), links, a)) for a in range(3)])
        ei = sp.Matrix([rational(direct_force((backward, nu), links, a)) for a in range(3)])
        force = -(eo+color_rotation(h)*ei)/2
        out['force'][ORIGIN] -= sp.kronecker_product(GAMMA[nu], force.T)
    return {name: dict(value) for name, value in out.items()}


def git_blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--algebra-only', action='store_true')
    args = parser.parse_args()
    checks = 0
    terms = all_terms()
    budgets = {name: sum(abs(t[0]) for t in ts) for name, ts in terms.items()}
    assert budgets == {'wilson': 48, 'product': 96, 'bianchi': 12,
                       'clover_divergence': 12, 'force': 24}
    assert sum(budgets.values()) == 192
    checks += 6
    counts = {name: len(ts) for name, ts in terms.items()}
    assert counts == {'wilson': 576, 'product': 1536, 'bianchi': 192,
                      'clover_divergence': 192, 'force': 96}
    checks += 5
    flat = [t for ts in terms.values() for t in ts]
    assert max(len(t[1]) for t in flat) == 6
    checks += 1
    edges = sorted({e for t in flat for e, sign in t[1]})
    vertices = {x for x, direction in edges} | {move(x, direction+1) for x, direction in edges}
    assert max(sum(abs(c) for c in x) for x in vertices) <= 3
    assert len(edges) == 256 and len(vertices) == 121
    checks += 2
    for i, j in PLANES:
        assert first_stencil(clover_words(ORIGIN, i, j)) == clover_stencil_formula(ORIGIN, i, j)
        checks += 1
    for i, j, k in TRIPLES:
        words = [(c, w) for c, w, gamma, x in terms['bianchi'] if gamma == (i, j, k)]
        assert len(words) == 48 and sum(abs(c) for c, w in words) == 3
        assert first_stencil(words) == {}
        checks += 2
    for nu in range(4):
        assert first_stencil(site_force_words(ORIGIN, nu)) == force_stencil_formula(ORIGIN, nu)
        checks += 1
    links = {e: stereographic(2*i+1) for i, e in enumerate(edges)}
    for e in [(ORIGIN, nu) for nu in range(4)] + [(move(ORIGIN, -(nu+1)), nu) for nu in range(4)]:
        represented = qsum(force_words(e), links)
        for a in range(3):
            assert 2*represented[a+1] == direct_force(e, links, a)
            checks += 1
    for mask in (0, 0b10000001, 0b01101001, 255):
        seams = {(mu, sign): (-1 if mask & (1 << (2*mu+(sign+1)//2)) else 1)
                 for mu in range(4) for sign in (-1, 1)}
        expected = direct_rows(links, seams)
        for name, ts in all_terms(seams).items():
            actual = word_row(ts, links)
            assert actual.keys() == expected[name].keys()
            for site in actual:
                assert actual[site] == expected[name][site]
                checks += 48
    for gamma in GAMMA:
        assert gamma.H == gamma and gamma*gamma == sp.eye(4)
        checks += 1
    charge = sp.kronecker_product(sp.eye(2), sp.kronecker_product(CHARGE, sp.eye(3)))
    for mu in range(4):
        for seed in (1, 7):
            r = color_rotation(stereographic(seed))
            for n in (sp.Matrix([1, 0, 0]), r[:, 1], r[:, 2]):
                j = color_generator(n)
                assert j.T*j == sp.eye(3)-n*n.T
                bm = -sp.kronecker_product((sp.eye(4)-GAMMA[mu])/2, j*r)
                bp = sp.kronecker_product((sp.eye(4)+GAMMA[mu])/2, r.T*j)
                d = sp.zeros(12).row_join(bm).col_join(bp.row_join(sp.zeros(12)))
                assert d.rank() == 8
                gram = d.H*d
                assert gram.H == gram and gram*gram == gram and sp.trace(gram) == 8
                assert (charge*d).T == -charge*d
                assert (charge*d).H*(charge*d) == gram
                checks += 6
    # Exact coefficient, saturation and moment arithmetic.
    assert F(1, 4)*192*6**2 == 1728
    assert 1728*24 == 41472
    assert F(1, 4)*12*6**2 == 108
    assert 108*24 == 2592
    assert 4*3*F(1, 4)*2*8 == 48
    assert 48*24 == 1152
    m = 2592
    q = F(544239649, 544242241)
    assert 0 < q < 1 and q == 1-F(m, 544242241)
    checks += 7
    result = {'status': 'PASS', 'exact_checks': checks,
              'literal_word_counts': counts,
              'absolute_word_budgets': {k: str(v) for k, v in budgets.items()},
              'total_budget': 192, 'maximum_word_length': 6,
              'support_vertices': len(vertices), 'support_edges': len(edges),
              'nonflat_full_spinor_rows_checked': 4*sum(len(v) for v in expected.values())*48,
              'link_rank_fixtures': 24, 'arithmetic': 'exact Fraction and SymPy'}
    if not args.algebra_only:
        registry = json.loads((HERE/'source_registry.json').read_text())
        for entry in registry['sources']:
            data = (HERE/entry['file']).read_bytes()
            assert git_blob(data) == entry['git_blob'], entry['file']
            checks += 1
        result['exact_checks'] = checks
        result['source_blobs'] = len(registry['sources'])
        result['sha256'] = {name: hashlib.sha256((HERE/name).read_bytes()).hexdigest()
                            for name in ('complete_ward_remainder.md',
                                         'verify_complete_ward_remainder.py',
                                         'source_registry.json')}
        certificate = HERE/'complete_ward_remainder_certificate.json'
        if args.check:
            assert json.loads(certificate.read_text()) == result
        else:
            certificate.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
