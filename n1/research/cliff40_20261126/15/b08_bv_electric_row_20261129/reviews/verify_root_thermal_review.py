"""Distinct root exact review: full source contacts and ordered thermal sewing.

Author: ChatGPT, GPT-6 Astra Pro, /root; human operator Li Botao.
The finite matrices verify algebra only, not the physical thermal integral.
No author verification code is imported.
"""
from itertools import combinations
import json
import sympy as s


def annihilation(slot):
    out = s.zeros(16)
    for mask in range(16):
        if mask & (1 << slot):
            out[mask ^ (1 << slot), mask] = (-1) ** ((mask & ((1 << slot) - 1)).bit_count())
    return out


def exterior(matrix):
    out = s.zeros(16)
    for row in range(16):
        rr = [j for j in range(4) if row & (1 << j)]
        for col in range(16):
            cc = [j for j in range(4) if col & (1 << j)]
            if len(rr) == len(cc):
                out[row, col] = matrix.extract(rr, cc).det()
    return out


def clean(matrix):
    return matrix.applyfunc(s.expand)


c = [annihilation(k) for k in range(4)]
sig = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
gam0 = s.diag(1, 1, -1, -1)
gam = [s.BlockMatrix([[s.zeros(2), s.I*p], [-s.I*p, s.zeros(2)]]).as_explicit() for p in sig]
rotation = s.Matrix([[s.Rational(3, 5), -s.Rational(4, 5)],
                     [s.Rational(4, 5), s.Rational(3, 5)]])
Bm = s.kronecker_product(rotation*s.diag(1, 4)*rotation.T, s.eye(2))
Binv = Bm.inv()
U = exterior(s.kronecker_product(rotation, s.eye(2)))
assert U.T*U == s.eye(16)
diagonal = [s.Rational(4, 2**((mask & 12).bit_count())) for mask in range(16)]
S = U*s.diag(*diagonal)*U.T
Si = S.inv()
Fm = Bm.det()*exterior(Binv)
assert S*S == Fm
for i, j in [(i, j) for i in range(4) for j in range(4)]:
    ann = Si*c[i]*S
    cre = S*c[j].H*Si
    assert clean(ann*cre+cre*ann) == Binv[i, j]*s.eye(16)


def spin_rows(matrix, values):
    return [sum((matrix[i, j]*values[j] for j in range(4)), s.zeros(16)) for i in range(4)]


def lambda_rows(F, site):
    return [F*c[2*site+1].H, -F*c[2*site].H, c[2*site]*F, c[2*site+1]*F]


clover_symbols = {}
leaf_counts = []
z = s.symbols('z0:3', nonzero=True)
for first, second in combinations(range(3), 2):
    paths = [((first, 1), (second, 1), (first, -1), (second, -1)),
             ((second, 1), (first, -1), (second, -1), (first, 1)),
             ((first, -1), (second, -1), (first, 1), (second, 1)),
             ((second, -1), (first, 1), (second, 1), (first, -1))]
    records = []
    for leaf, path in enumerate(paths):
        pos = [0, 0, 0]
        for direction, orientation in path:
            if orientation < 0:
                pos[direction] -= 1
            records.append((leaf, tuple(pos), direction, orientation))
            if orientation > 0:
                pos[direction] += 1
        assert pos == [0, 0, 0]
    for direction in range(3):
        symbol = s.S.Zero
        for leaf, pos, axis, orientation in records:
            if axis == direction:
                symbol += s.Rational(orientation, 4)*s.prod(z[k]**pos[k] for k in range(3))*(1+z[direction])
        expected = s.S.Zero
        if direction == second:
            expected += (1+(z[second]+1/z[second])/2)*(z[first]-1/z[first])/2
        if direction == first:
            expected -= (1+(z[first]+1/z[first])/2)*(z[second]-1/z[second])/2
        assert s.expand(symbol-expected) == 0
        clover_symbols[first, second, direction] = s.expand(symbol)
        for N in (36, 39):
            incidents = {(tuple((-p) % N for p in pos), leaf)
                         for leaf, pos, axis, orientation in records if axis == direction}
            assert len(incidents) == (8 if direction in (first, second) else 0)
            leaf_counts.append(len(incidents))
creation_symbol = s.zeros(2)
for (first, second, direction), symbol in clover_symbols.items():
    reverse = symbol.subs({zi:1/zi for zi in z}, simultaneous=True)
    creation_symbol += -s.I*sig[direction]*(gam[first]*gam[second])[:2, :2]*s.Matrix([[0, 1], [-1, 0]])*reverse
expected_creation = sum(((z[direction]-1/z[direction])/(2*s.I)
                        *(2+sum((z[k]+1/z[k])/2 for k in range(3) if k != direction))
                        *sig[direction]*s.Matrix([[0, 1], [-1, 0]]) for direction in range(3)), s.zeros(2))
assert clean(creation_symbol-expected_creation) == s.zeros(2)
third_root = (-1+s.I*s.sqrt(3))/2
assert s.simplify(creation_symbol.subs({z[0]:third_root,z[1]:1,z[2]:1})-2*s.sqrt(3)*sig[0]*s.Matrix([[0,1],[-1,0]])) == s.zeros(2)

result = []
for family in range(2):
    bp = s.Matrix([[s.Rational(1, 3), s.Rational(2, 7)],
                   [s.Rational(2, 7), -s.Rational(1, 5)]])
    if family:
        bp = s.Matrix([[s.Rational(-3, 11), s.Rational(4, 13)],
                       [s.Rational(4, 13), s.Rational(2, 17)]])
    Bp = s.kronecker_product(bp, s.eye(2))
    assert Bp*Bm != Bm*Bp
    pairp = -s.Rational(2, 7)*c[0]*c[2] + s.I*s.Rational(3, 11)*c[1]*c[3]
    pairp += (family+1)*s.Rational(1, 5)*c[0]*c[1]
    holes = s.trace(Binv*Bp)*s.eye(16)
    for i in range(4):
        for j in range(4):
            holes -= (Bp*Binv)[i, j]*c[i].H*c[j]
    Fp = clean(pairp*Fm+Fm*pairp.H+Fm*holes)
    assert Fp.H == Fp
    assert Fp*Fm != Fm*Fp
    rotated = U.T*Fp*U
    Sp = U*s.Matrix(16, 16, lambda i, j: rotated[i, j]/(diagonal[i]+diagonal[j]))*U.T
    assert clean(S*Sp+Sp*S-Fp) == s.zeros(16)
    Sip = -Si*Sp*Si
    LB, LBp = [s.zeros(16) for _ in range(4)], [s.zeros(16) for _ in range(4)]
    for site in range(2):
        spin = (s.Rational(2+site, 5)*gam[0]*gam[1]
                -s.Rational(3-site, 7)*gam[0]*gam[2]
                +s.Rational(1+2*site, 11)*gam[1]*gam[2])
        spinp = (s.Rational(5+site, 13)*gam[0]*gam[1]
                 +s.Rational(7-site, 17)*gam[0]*gam[2]
                 -s.Rational(2+site, 19)*gam[1]*gam[2])
        term = spin_rows(spin, lambda_rows(Fm, site))
        termp = [x+y for x, y in zip(spin_rows(spinp, lambda_rows(Fm, site)),
                                     spin_rows(spin, lambda_rows(Fp, site)))]
        LB = [x+y for x, y in zip(LB, term)]
        LBp = [x+y for x, y in zip(LBp, termp)]
    B = [clean(Si*x*Si) for x in LB]
    Bprime = [clean(Sip*x*Si+Si*y*Si+Si*x*Sip) for x, y in zip(LB, LBp)]
    left_divided = [clean(S*(-Fm.inv()*Fp*Fm.inv()*x+Fm.inv()*y)*Si)
                    for x, y in zip(LB, LBp)]
    for site in range(2):
        for direction in range(3):
            LE = spin_rows(gam0*gam[direction], lambda_rows(Fm, site))
            LEp = spin_rows(gam0*gam[direction], lambda_rows(Fp, site))
            E = [clean(Si*x*Si) for x in LE]
            Ep = [clean(Sip*x*Si+Si*y*Si+Si*x*Sip) for x, y in zip(LE, LEp)]
            V = [clean(Si*y*Si+2*Si*x*Sip) for x, y in zip(LE, LEp)]
            principal = clean(sum((2*(bb.H*ee-ee.H*bb) for bb, ee in zip(B, E)), s.zeros(16)))
            assert principal == s.zeros(16)
            contact = clean(sum((vv.H*bb+bb.H*vv-2*ee.H*bp-2*ep.H*bb
                                  for vv, bb, ee, bp, ep in zip(V, B, E, Bprime, Ep)), s.zeros(16)))
            claimed = clean(-sum((ee.H*dd+dd.H*ee for ee, dd in zip(E, left_divided)), s.zeros(16)))
            assert contact == claimed
            assert contact != s.zeros(16)
            result.append({'family':family, 'source_site':site, 'direction':direction+1,
                           'complete_contact_is_nonzero':True, 'exact_identity':True})
T = s.Matrix([[3, 1, 0, 0], [1, 4, 1, 0], [0, 1, 5, 1], [0, 0, 1, 6]])
electric = [s.Matrix(4, 4, lambda i, j: (i+1)*(j+1)+a+1+s.I*(2*i-j+a))
            for a in range(4)]
magnetic = [s.Matrix(4, 4, lambda i, j: (i+1)**2-(j+1)*(a+2)+s.I*(i+2*j-a))
            for a in range(4)]
sewing = []
for N in (36, 39):
    t = N//3
    contact = sum((s.trace(T**N*(ee.H*bb+bb.H*ee))/2
                   for ee, bb in zip(electric, magnetic)), s.S.Zero)
    values, commutators = {}, {}
    for separation in (t-1, t, t+1):
        left, right = T**(N-separation), T**separation
        values[separation] = s.expand(sum((s.trace(left*(ee.H*right*bb+bb.H*right*ee))/2
                                          for ee, bb in zip(electric, magnetic)), s.S.Zero))
        commutators[separation] = s.expand(sum((s.trace(left*(ee.H*(right*bb-bb*right)
                                                           +bb.H*(right*ee-ee*right)))/2
                                               for ee, bb in zip(electric, magnetic)), s.S.Zero))
        assert values[separation] == s.expand(contact+commutators[separation])
        assert commutators[separation] != 0
    assert s.expand(values[t+1]-values[t-1]) == s.expand(commutators[t+1]-commutators[t-1])
    assert values[t+1] != values[t-1]
    sewing.append({'N':N, 't':t, 'contact_derivative_exactly_zero':True,
                   'both_source_commutators_retained':True, 'mixed_derivative_nonzero':True})

print(json.dumps({'passed':True, 'additional_primary_groups':0,
                  'full_four_mode_Fock_dimension':16,
                  'noncommuting_density_derivative_families':2,
                  'complete_clover_Laurent_symbols_checked':len(clover_symbols),
                  'clover_incidence_periods':[36,39],
                  'complete_flat_pairing_symbol_verified':True,
                  'complete_four_spinor_cases':result,
                  'ordered_thermal_sewing_cases':sewing,
                  'physical_thermal_bound_inferred':False},sort_keys=True))
