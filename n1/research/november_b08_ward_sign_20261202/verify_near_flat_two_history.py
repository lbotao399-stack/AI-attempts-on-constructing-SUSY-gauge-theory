"""Exact original-link/clover/spin checks for the near-flat obstruction.

SymPy is used only for exact integer/rational polynomial and matrix algebra.
No floating-point arithmetic or original multi-link Haar integral is used.
"""
import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path
import sympy as s


groups = Counter()


def check(name, condition):
    assert bool(condition), name
    groups[name] += 1


def equal(name, left, right):
    if isinstance(left, s.MatrixBase):
        check(name, all(s.expand(z) == 0 for z in left-right))
    else:
        check(name, s.expand(left-right) == 0)


def qmul(left, right):
    a, x, y, z = left
    b, u, v, w = right
    return tuple(s.expand(c) for c in
                 (a*b-x*u-y*v-z*w,
                  a*u+x*b+y*w-z*v,
                  a*v+y*b+z*u-x*w,
                  a*w+z*b+x*v-y*u))


def qconj(value):
    return (value[0], -value[1], -value[2], -value[3])


def qprod(values):
    out = (s.Integer(1), s.Integer(0), s.Integer(0), s.Integer(0))
    for value in values:
        out = qmul(out, value)
    return out


epsilon = s.Symbol('epsilon', real=True)
den = 16+epsilon**2
links = []
for axis in (3, 1, 2):
    row = [16-epsilon**2, s.Integer(0), s.Integer(0), s.Integer(0)]
    row[axis] = 8*epsilon
    links.append(tuple(row))
links.append((den, s.Integer(0), s.Integer(0), s.Integer(0)))
for link in links:
    norm = qmul(link, qconj(link))
    equal('exact_SU2_link_identity', norm[0], den**2)
    for x in norm[1:]:
        equal('exact_SU2_link_identity', x, 0)

expected = {(0, 1): (2, 1), (0, 2): (1, -1), (1, 2): (3, 1)}
leaf_count = 0
for mu in range(4):
    for nu in range(mu+1, 4):
        # All four original based leaves with the same orientation.
        routes = [((mu,1),(nu,1),(mu,-1),(nu,-1)),
                  ((nu,1),(mu,-1),(nu,-1),(mu,1)),
                  ((mu,-1),(nu,-1),(mu,1),(nu,1)),
                  ((nu,-1),(mu,1),(nu,1),(mu,-1))]
        leaves = []
        for route in routes:
            value = qprod([links[k] if sign == 1 else qconj(links[k])
                           for k, sign in route])
            leaves.append(value)
            leaf_count += 1
            for entry, target in zip(qmul(value,qconj(value)),
                                      (den**8,0,0,0)):
                equal('complete_leaf_unitarity', entry, target)
        # Imaginary quaternion basis is 2*T_a, hence curvature component
        # relative to T_a is twice the quaternion-vector component.
        clover = [s.expand(sum(v[j]-qconj(v)[j] for v in leaves)/8)
                  for j in range(4)]
        for j in range(4):
            target = 0
            if (mu,nu) in expected and j == expected[(mu,nu)][0]:
                target = expected[(mu,nu)][1]*128*epsilon**2*(16-epsilon**2)**2
            equal('four_leaf_complete_clover', clover[j], target)
        for value in leaves:
            target = 8192*epsilon**4 if (mu,nu) in expected else 0
            equal('exact_original_plaquette_price', den**4-value[0], target)
check('all_planes_and_leaves_retained', leaf_count == 24)
equal('canonical_curvature_tangent',
      s.limit(256*(16-epsilon**2)**2/(16+epsilon**2)**4, epsilon, 0), 1)
equal('total_original_energy', 3*8192, 24576)
check('total_action_upper_constant', s.Rational(24576,16**4) == s.Rational(3,8))

ys = s.symbols('y0:4', real=True)
equal('full_fine_gap_polynomial',
      (sum(ys)-s.Rational(1,2))**2+sum(y*(2-y) for y in ys),
      s.Rational(1,4)+sum(ys)+2*sum(ys[i]*ys[j] for i in range(4) for j in range(i+1,4)))
check('all_field_Neumann_margin', s.Rational(1,2)-6*s.Rational(1,24) == s.Rational(1,4))

one = s.eye(2)
zero = s.zeros(2)
pauli = [s.Matrix([[0,1],[1,0]]), s.Matrix([[0,-s.I],[s.I,0]]),
         s.diag(1,-1)]
gamma = [zero.row_join(one).col_join(one.row_join(zero))]
gamma += [zero.row_join(-s.I*p).col_join((s.I*p).row_join(zero)) for p in pauli]
charge = gamma[0]*gamma[2]
for mu in range(4):
    equal('full_Clifford_Hermiticity', gamma[mu].conjugate().T, gamma[mu])
    for nu in range(4):
        equal('full_Clifford_relations', gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu],
              2*s.eye(4) if mu == nu else s.zeros(4))
equal('original_charge_skewness', charge.T, -charge)
for mu in range(4):
    equal('original_charge_intertwiner', gamma[mu].T*charge, -charge*gamma[mu])
for mu in range(4):
    for nu in range(mu+1,4):
        bivector = gamma[mu]*gamma[nu]
        equal('complete_bivector_covariance_sign', charge.inv()*bivector.T,
              -bivector*charge.inv())

electric = [-gamma[0]*gamma[2], gamma[0]*gamma[1], s.zeros(4)]
magnetic = [s.zeros(4), s.zeros(4), gamma[1]*gamma[2]]
ordinary = [electric[j]+magnetic[j] for j in range(3)]
mixing = [gamma[0]*electric[j] for j in range(3)]
current = [gamma[0]*ordinary[j]-2*mixing[j] for j in range(3)]


def read_rows(f, g, e_rows=electric, b_rows=magnetic):
    prop = ((g-f)*s.eye(4)+(g+f)*gamma[0])/2
    ordinary_rows = [e_rows[j]+b_rows[j] for j in range(3)]
    mixing_rows = [gamma[0]*e_rows[j] for j in range(3)]
    current_rows = [gamma[0]*ordinary_rows[j]-2*mixing_rows[j] for j in range(3)]
    def read(insertions):
        # Exact original negative-Gaussian contraction and original C-readers.
        covariance = sum((-insertions[j]*prop*ordinary_rows[j]*charge.inv()
                          for j in range(3)), s.zeros(4))
        return [s.expand(s.trace(charge*covariance)),
                s.expand(s.trace(charge*gamma[0]*covariance))]
    return read(ordinary_rows), read(mixing_rows), read(current_rows)


f, g = s.symbols('f g', real=True)
c, mixed, full_current = read_rows(f, g)
equal('complete_c1_coefficient', c[0], 6*(g-f))
equal('complete_c2_coefficient', c[1], -2*(f+g))
equal('complete_p_plus', (c[1]+c[0])/2, 2*g-4*f)
equal('complete_p_minus', (c[1]-c[0])/2, 2*f-4*g)
equal('complete_Q_plus', (mixed[0]+mixed[1])/2, -4*f)
equal('complete_Q_minus', (mixed[0]-mixed[1])/2, -4*g)


def centered(row):
    return s.expand((row.subs({f:f/2,g:2*g}, simultaneous=True)
                     -row.subs({f:2*f,g:g/2}, simultaneous=True))/2)


tau = list(map(centered, mixed))
ss = list(map(centered, full_current))
numerator = s.expand(ss[1]*tau[0]-ss[0]*tau[1])
determinant = s.expand(c[0]*tau[1]-c[1]*tau[0])
equal('actual_complete_numerator_coefficient', numerator, 9*(f*f-g*g))
equal('actual_complete_determinant_coefficient', determinant, -12*(f*f-g*g))
equal('centered_bare_mass_ratio', numerator+s.Rational(3,4)*determinant, 0)
equal('full_current_identity_first_reader', ss[0], centered(c[1])-2*tau[0])
equal('full_current_identity_second_reader', ss[1], centered(c[0])-2*tau[1])
equal('two_distinct_independent_histories', 16*(ss[1]*tau[0]-ss[0]*tau[1]),
      144*(f*f-g*g))
equal('two_history_exchange', (16*ss[1])*tau[0]-(16*ss[0])*tau[1],
      144*(f*f-g*g))
# Independent histories retain the antisymmetric mixed-source term.  The
# original s(U) tau(V) rows above, not a pointwise derivative determinant,
# supply the actual leading coefficient.
up, um, uq, ur, vp, vm, vq, vr = s.symbols('up um uq ur vp vm vq vr')
unsym = (up-um-2*(uq-ur))*(vq+vr)-(up+um-2*(uq+ur))*(vq-vr)
rowdet = 2*(up*vr-um*vq)
contact = -4*(uq*vr-ur*vq)
equal('independent_history_antisymmetric_term_retained', unsym, rowdet+contact)
exchange = {up:vp,um:vm,uq:vq,ur:vr,vp:up,vm:um,vq:uq,vr:ur}
equal('mixed_term_cancels_after_history_exchange',
      contact+contact.subs(exchange,simultaneous=True), 0)
equal('proportional_leading_rows_cancel_mixed_term',
      contact.subs({vq:16*uq,vr:16*ur},simultaneous=True), 0)
check('mixed_term_does_not_vanish_for_general_histories', s.expand(contact) != 0)
for e_rows, b_rows in ((electric,[s.zeros(4)]*3),([s.zeros(4)]*3,magnetic)):
    _, mr, sr = read_rows(f,g,e_rows,b_rows)
    mt, st = list(map(centered,mr)), list(map(centered,sr))
    equal('omitted_current_negative_control', st[1]*mt[0]-st[0]*mt[1], 0)
check('reverse_arc_is_not_discarded', s.expand(numerator.subs(g,0)-numerator) == 9*g*g)

# Direct finite inverses check the two original temporal orientations and
# seam signs, including both period parities. The proof is the general finite
# geometric identity, not extrapolation from these checks.
ap_entries = 0
for period in range(3,11):
    shift = s.zeros(period)
    for t in range(period-1):
        shift[t,t+1] = 1
    shift[period-1,0] = -1
    equal('actual_antiperiodic_seam', shift**period, -s.eye(period))
    first = (s.eye(period)/2-shift).inv()
    second = (s.eye(period)/2-shift.T).inv()
    for t in range(1,period):
        forward = s.Rational(2)**(1-t)/(1+s.Rational(2)**(-period))
        reverse = s.Rational(2)**(1-period+t)/(1+s.Rational(2)**(-period))
        equal('direct_AP_inverse_forward', first[t,0], -forward)
        equal('direct_AP_inverse_reverse', second[t,0], reverse)
        ap_entries += 2

for period in (36,39,42,45,93,96,192,729):
    t = period//3
    forward = s.Rational(2)**(1-t)/(1+s.Rational(2)**(-period))
    reverse = s.Rational(2)**(1-period+t)/(1+s.Rational(2)**(-period))
    check('required_period_strict_source_sign', numerator.subs({f:forward,g:reverse}) > 0)
    check('required_period_strict_determinant_sign', determinant.subs({f:forward,g:reverse}) < 0)
    check('required_period_conditional_norm_sign', 2*reverse-4*forward < 0)
    check('required_period_other_conditional_norm_sign', 2*forward-4*reverse > 0)

parser = argparse.ArgumentParser()
parser.add_argument('--source-cache', type=Path)
args = parser.parse_args()
source_hashes = 0
if args.source_cache:
    manifest = json.loads(Path(__file__).with_name('near_flat_source_manifest.json').read_text())
    for entry in manifest['sources']:
        data = (args.source_cache/entry['commit']/entry['path']).read_bytes()
        check('immutable_source_git_blob', hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == entry['git_blob'])
        check('immutable_source_sha256', hashlib.sha256(data).hexdigest() == entry['sha256'])
        source_hashes += 1
print(json.dumps({'status':'PASS','assertions':sum(groups.values()),'groups':dict(sorted(groups.items())),
                  'complete_based_clover_leaves':leaf_count,'direct_AP_inverse_entries':ap_entries,
                  'immutable_sources_checked':source_hashes,
                  'arithmetic':'exact SymPy integer/rational polynomial and Clifford matrix algebra',
                  'unrestricted_physical_Haar_integral_evaluated':False,
                  'Lean_verified':False,'score_credit_claimed':False},sort_keys=True,indent=2))
