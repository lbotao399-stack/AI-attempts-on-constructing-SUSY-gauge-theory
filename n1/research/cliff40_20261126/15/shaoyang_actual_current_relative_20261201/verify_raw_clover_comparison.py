#!/usr/bin/env python3
"""Exact raw-current coefficient obstruction on the original N=36 torus.

This checks all four clover leaves, all six planes, all four output rows,
and all three adjoint colors. It does not evaluate the Wilson measure,
canonical electric differential kernel, a thermal Q norm, or B/G.
"""
from itertools import product
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sympy as s

N = 36
I = s.I
ID2 = s.eye(2)
ID4 = s.eye(4)
PAULI = (s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -I], [I, 0]]), s.diag(1, -1))
GENERATORS = tuple(-I * q / 2 for q in PAULI)
GAMMA = (s.diag(1, 1, -1, -1),) + tuple(
    s.BlockMatrix([[s.zeros(2), I*q], [-I*q, s.zeros(2)]]).as_explicit()
    for q in PAULI)
G5 = GAMMA[0]*GAMMA[1]*GAMMA[2]*GAMMA[3]


def same(a, b):
    assert a.shape == b.shape
    assert all(s.expand(x) == 0 for x in a-b)


def shift(site, direction, sign):
    t = list(site)
    t[direction] = (t[direction] + sign) % N
    return tuple(t)


def exponent(site, direction, magnetic_sign=1):
    if direction == 1:
        return site[0] % 4
    if direction == 3:
        return (magnetic_sign*site[2]) % 4
    return 0


def link(site, direction, magnetic_sign=1):
    n = exponent(site, direction, magnetic_sign)
    return s.diag(I**n, I**(-n))


def loop_exponent(site, path, magnetic_sign=1):
    start = site
    total = 0
    for direction, sign in path:
        if sign == 1:
            total += exponent(site, direction, magnetic_sign)
            site = shift(site, direction, 1)
        else:
            site = shift(site, direction, -1)
            total -= exponent(site, direction, magnetic_sign)
    assert site == start
    return total % 4


def four_paths(mu, nu):
    return (((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
            ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
            ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
            ((nu, -1), (mu, 1), (nu, 1), (mu, -1)))


def curvature_from_exponents(exps):
    out = s.zeros(2)
    for n in exps:
        u = s.diag(I**n, I**(-n))
        out += u-u.H
    return s.simplify(out/8)


def original_coefficient(curvatures, planes):
    # All four outputs and all twelve spin-color columns retained.
    out = s.zeros(4, 12)
    for mu, nu in planes:
        f = curvatures[(mu, nu)]
        color = [-2*s.trace(t*f) for t in GENERATORS]
        g = GAMMA[mu]*GAMMA[nu]
        for a in range(4):
            for b in range(4):
                for j in range(3):
                    out[a, 3*b+j] += g[a, b]*color[j]
    return out.applyfunc(s.expand)


def run(repo):
    for mu in range(4):
        same(GAMMA[mu].H, GAMMA[mu])
        for nu in range(4):
            same(GAMMA[mu]*GAMMA[nu]+GAMMA[nu]*GAMMA[mu],
                 (2 if mu == nu else 0)*ID4)
    same(G5.H, G5)
    same(G5*G5, ID4)
    assert s.trace(G5) == 0
    p_plus = (ID4+G5)/2
    p_minus = (ID4-G5)/2
    assert p_plus.rank() == p_minus.rank() == 2

    planes = [(mu, nu) for mu in range(4) for nu in range(mu+1, 4)]
    # Period 4 in x0 and x2; none in x1 and x3. Since 4 divides N,
    # residues plus the displayed physical seams cover the full torus.
    reps = list(product((0, 1, 2, 3, N-1), (0, N-1),
                        (0, 1, 2, 3, N-1), (0, N-1)))
    leaves_checked = 0
    for site in reps:
        for direction in range(4):
            u = link(site, direction)
            same(u.H*u, ID2)
            assert u.det() == 1
        for mu, nu in planes:
            exps = [loop_exponent(site, path) for path in four_paths(mu, nu)]
            expected = 1 if (mu, nu) in ((0, 1), (2, 3)) else 0
            assert exps == [expected]*4
            leaves_checked += 4
    fs = {p:curvature_from_exponents(
        [loop_exponent((0, 0, 0, 0), q) for q in four_paths(*p)]) for p in planes}
    for p in planes:
        same(fs[p], I*PAULI[2] if p in ((0, 1), (2, 3)) else s.zeros(2))
    ce = original_coefficient(fs, [(0, j) for j in (1, 2, 3)])
    cb = original_coefficient(fs, [(i, j) for i in (1, 2, 3) for j in range(i+1, 4)])
    cc = ce+cb
    f = -s.Integer(2)
    e = f*GAMMA[0]*GAMMA[1]
    b = f*GAMMA[2]*GAMMA[3]
    same((e+b).H*(e+b), 2*f*f*(ID4-G5))
    same(b.H*b, f*f*ID4)
    same(e.H*b, -f*f*G5)
    same(b.H*e, -f*f*G5)
    assert e.H*b != s.zeros(4) and b.H*e != s.zeros(4)
    assert cc.rank() == 2 and cb.rank() == 4
    assert ce.shape == cb.shape == cc.shape == (4, 12)
    # A real test vector in the full twelve-dimensional input space;
    # it tests a universal operator inequality, not a measure restriction.
    v4 = p_plus.columnspace()[0]
    v12 = s.zeros(12, 1)
    for spin in range(4):
        v12[3*spin+2] = v4[spin]
    same(cc*v12, s.zeros(4, 1))
    bnorm = s.simplify((cb*v12).dot(s.conjugate(cb*v12)))
    assert bnorm > 0
    k = s.symbols('k', real=True)
    witness = s.simplify((v12.H*(k*cc.H*cc-cb.H*cb)*v12)[0])
    assert witness == -bnorm
    # Opposite duality must flip, not remove, the missing chiral block.
    opposite = {p:curvature_from_exponents(
        [loop_exponent((0, 0, 0, 0), q, -1) for q in four_paths(*p)]) for p in planes}
    ne = original_coefficient(opposite, [(0, j) for j in (1, 2, 3)])
    nb = original_coefficient(opposite, [(i, j) for i in (1, 2, 3) for j in range(i+1, 4)])
    same((e-b).H*(e-b), 2*f*f*(ID4+G5))
    assert (ne+nb).rank() == 2
    # Both mixed terms are needed: dropping either gives a false positive
    # full-current quadratic form on the exact null vector.
    wrong = ce.H*ce+cb.H*cb+ce.H*cb
    assert s.simplify((v12.H*wrong*v12)[0]) == bnorm
    # Sharp two-plane coefficient comparison away from exact cancellation.
    aa, bb = s.symbols('aa bb', real=True)
    ee = aa*GAMMA[0]*GAMMA[1]
    mb = bb*GAMMA[2]*GAMMA[3]
    same((ee+mb).H*(ee+mb),
         (aa-bb)**2*p_plus+(aa+bb)**2*p_minus)
    for eps in (s.Rational(1, 2), s.Rational(1, 4), s.Rational(1, 8)):
        h = ((1+eps)*GAMMA[0]*GAMMA[1]+GAMMA[2]*GAMMA[3])
        same(h.H*h, eps**2*p_plus+(2+eps)**2*p_minus)
    source_paths = [
      'n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/signed/inputs/original_condition.md',
      'n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/signed/inputs/current_and_ward.md',
      'n1/research/cliff40_20261126/15/b08_bv_physical_margin_20261201/signed/verify_complete_ward_clover_cancellation.py']
    pin = '890995fbbfb84c8b839ad648dcfa45799e28498f'
    sources = []
    # Root integration: validate byte-identical copied sources offline;
    # retain original git lookup for standalone scratch reproduction.
    manifest = Path(__file__).resolve().parent / 'input_provenance.json'
    records = json.loads(manifest.read_text())['copied_sources'] if manifest.exists() else []
    for path in source_paths:
        matches = [r for r in records if r['commit'] == pin and r['path'] == path]
        if matches:
            record = matches[0]
            data = (manifest.parent / record['local']).read_bytes()
            blob = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
            assert blob == record['git_blob']
            assert hashlib.sha256(data).hexdigest() == record['sha256']
        else:
            blob = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', pin+':'+path], text=True).strip()
        sources.append({'commit':pin, 'path':path, 'blob':blob})
    return {
      'status':'pass', 'arithmetic':'exact SymPy Gaussian integers and rationals',
      'sympy':s.__version__, 'N':N, 'periodic_representatives':len(reps),
      'four_leaf_checks':leaves_checked, 'source_matrix_shape':[4, 12],
      'full_current_rank':int(cc.rank()), 'magnetic_rank':int(cb.rank()),
      'witness_magnetic_square':str(bnorm), 'witness_comparison_square':str(witness),
      'mixed_orders_retained':2, 'negative_controls':['one mixed order omitted fails',
        'opposite duality flips kernel', 'near-cancellation constants 4,16,64'],
      'scope':'raw original clover coefficient matrices only; no thermal Q or B/G claim',
      'sources':sources,
    }

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-repo', type=Path, default=Path.cwd())
    args = parser.parse_args()
    print(json.dumps(run(args.source_repo), indent=2, sort_keys=True))
