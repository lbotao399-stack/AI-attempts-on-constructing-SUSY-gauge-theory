#!/usr/bin/env python3
"""Exact convention and finite-algebra replay for the physical mass packet.

Author: GPT-6 Astra Pro /root/mass, under Li Botao.
Uses rational arithmetic only. The compact-link checks are actual Wilson
field identities. The transfer-word and full 64-state Fock checks are
finite algebra, not evaluations of the interacting physical measure.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod
from pathlib import Path
import hashlib
import json


@dataclass(frozen=True)
class Q:
    real: F = F(0)
    imag: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, "real", F(self.real))
        object.__setattr__(self, "imag", F(self.imag))

    @staticmethod
    def cast(value):
        return value if isinstance(value, Q) else Q(value)

    def __add__(self, other):
        other = Q.cast(other)
        return Q(self.real + other.real, self.imag + other.imag)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.real, -self.imag)

    def __sub__(self, other):
        return self + (-Q.cast(other))

    def __rsub__(self, other):
        return Q.cast(other) + (-self)

    def __mul__(self, other):
        other = Q.cast(other)
        return Q(self.real * other.real - self.imag * other.imag,
                 self.real * other.imag + self.imag * other.real)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = Q.cast(other)
        denominator = other.real**2 + other.imag**2
        assert denominator
        return self * Q(other.real / denominator, -other.imag / denominator)

    def __bool__(self):
        return bool(self.real or self.imag)


def mat(rows):
    return tuple(tuple(Q.cast(x) for x in row) for row in rows)


def eye(n):
    return mat([[int(i == j) for j in range(n)] for i in range(n)])


def add(a, b):
    return tuple(tuple(x + y for x, y in zip(ar, br))
                 for ar, br in zip(a, b))


def scale(a, c):
    return tuple(tuple(c * x for x in row) for row in a)


def mul(a, b):
    return tuple(tuple(sum((a[i][k] * b[k][j] for k in range(len(b))), Q())
                       for j in range(len(b[0]))) for i in range(len(a)))


def transpose(a):
    return tuple(zip(*a))


def trace(a):
    return sum((a[i][i] for i in range(len(a))), Q())


def determinant(a):
    a = [list(row) for row in a]
    value = Q(1)
    for col in range(len(a)):
        pivot = next(row for row in range(col, len(a)) if a[row][col])
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            value = -value
        pivot_value = a[col][col]
        value *= pivot_value
        for row in range(col + 1, len(a)):
            ratio = a[row][col] / pivot_value
            for j in range(col + 1, len(a)):
                a[row][j] -= ratio * a[col][j]
    return value


def power(a, n):
    out = eye(len(a))
    for _ in range(n):
        out = mul(out, a)
    return out


def diag(entries):
    return mat([[entries[i] if i == j else 0
                 for j in range(len(entries))] for i in range(len(entries))])


counts = {}
imaginary = Q(0, 1)
pauli = [
    mat([[0, 1], [1, 0]]),
    mat([[0, -imaginary], [imaginary, 0]]),
    mat([[1, 0], [0, -1]]),
]
gamma = [diag([1, 1, -1, -1])]
for sigma in pauli:
    gamma.append(mat([[0 if (i < 2) == (j < 2) else
                       (imaginary if i < 2 else -imaginary) * sigma[i % 2][j % 2]
                       for j in range(4)] for i in range(4)]))
charge = mul(gamma[0], gamma[2])
gamma5 = mul(mul(mul(gamma[0], gamma[1]), gamma[2]), gamma[3])
reflection = scale(mul(gamma[0], gamma5), imaginary)
for mu in range(4):
    assert mul(transpose(gamma[mu]), charge) == scale(mul(charge, gamma[mu]), -1)
    for nu in range(4):
        assert add(mul(gamma[mu], gamma[nu]), mul(gamma[nu], gamma[mu])) == scale(eye(4), 2 * int(mu == nu))
assert mul(reflection, reflection) == eye(4)
assert determinant(reflection) == Q(1)
assert mul(mul(transpose(reflection), charge), reflection) == charge
assert mul(mul(transpose(reflection), mul(charge, gamma[0])), reflection) == scale(mul(charge, gamma[0]), -1)
for mu in range(4):
    assert mul(mul(reflection, gamma[mu]), reflection) == scale(gamma[mu], -1 if mu == 0 else 1)
counts["clifford_charge_and_reflection_identities"] = 28
charge12 = mat([[charge[i // 3][j // 3] if i % 3 == j % 3 else 0
                 for j in range(12)] for i in range(12)])
reflection12 = mat([[reflection[i // 3][j // 3] if i % 3 == j % 3 else 0
                     for j in range(12)] for i in range(12)])
assert mul(mul(transpose(reflection12), charge12), reflection12) == charge12
assert determinant(reflection12) == Q(1)
counts["complete_majorana_coordinates"] = 12

# U=q0 I-i q_a sigma_a: quaternion multiplication has the usual +cross.
def qmul(a, b):
    return (
        a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
        a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
        a[0]*b[2]+a[2]*b[0]+a[3]*b[1]-a[1]*b[3],
        a[0]*b[3]+a[3]*b[0]+a[1]*b[2]-a[2]*b[1],
    )


def qinv(a):
    return (a[0], -a[1], -a[2], -a[3])


quaternions = [tuple(map(F, row)) for row in [
    (1, 0, 0, 0), (F(3, 5), F(4, 5), 0, 0),
    (F(5, 13), 0, F(12, 13), 0),
    (F(8, 17), 0, 0, F(15, 17)),
    (F(1, 2), F(1, 2), F(1, 2), F(1, 2)),
    (F(1, 2), -F(1, 2), F(1, 2), -F(1, 2)),
]]
for q in quaternions:
    assert sum(x*x for x in q) == 1

period = 4
sites = list(product(range(period), repeat=4))


def shifted(x, mu, direction=1):
    return x[:mu] + ((x[mu] + direction) % period,) + x[mu+1:]


def reflected(x):
    return ((-x[0]) % period,) + x[1:]


links = {(x, mu): quaternions[(sum((j+2)*x[j] for j in range(4))
                             + mu + x[mu]*x[(mu+1) % 4]) % len(quaternions)]
         for x in sites for mu in range(4)}
reflected_links = {}
for x in sites:
    for mu in range(4):
        reflected_links[x, mu] = (qinv(links[shifted(reflected(x), 0, -1), 0])
                                  if mu == 0 else links[reflected(x), mu])


def transport(gauge, x, mu, direction):
    return gauge[x, mu] if direction == 1 else qinv(gauge[shifted(x, mu, -1), mu])


def seam(x, mu, direction):
    return -1 if mu == 0 and ((direction == 1 and x[0] == period-1)
                              or (direction == -1 and x[0] == 0)) else 1


def spin_seam(x):
    return 1 if x[0] == 0 else -1


def adjoint(q):
    cols = []
    for color in range(3):
        basis = (F(0),) + tuple(F(int(j == color)) for j in range(3))
        cols.append(qmul(qmul(q, basis), qinv(q))[1:])
    return tuple(tuple(cols[j][i] for j in range(3)) for i in range(3))


hopping_entries = 0
left_hopping_spin = {(mu, direction): mul(add(eye(4), scale(gamma[mu], -direction)), reflection)
                     for mu in range(4) for direction in (-1, 1)}
right_hopping_spin = {(mu, direction): mul(reflection, add(eye(4), scale(gamma[mu], direction if mu == 0 else -direction)))
                      for mu in range(4) for direction in (-1, 1)}
for x in sites:
    for mu in range(4):
        for direction in (-1, 1):
            reflected_direction = -direction if mu == 0 else direction
            y = shifted(x, mu, direction)
            assert reflected(y) == shifted(reflected(x), mu, reflected_direction)
            left_sign = seam(x, mu, direction) * spin_seam(y)
            right_sign = spin_seam(x) * seam(reflected(x), mu, reflected_direction)
            assert left_sign == right_sign
            left_color = adjoint(transport(reflected_links, x, mu, direction))
            right_color = adjoint(transport(links, reflected(x), mu, reflected_direction))
            assert left_color == right_color
            left_spin = left_hopping_spin[mu, direction]
            right_spin = right_hopping_spin[mu, direction]
            for a, b, r, s in product(range(4), range(4), range(3), range(3)):
                assert left_sign * left_spin[a][b] * left_color[r][s] == right_sign * right_spin[a][b] * right_color[r][s]
                hopping_entries += 1
counts["literal_full_wilson_hopping_entries"] = hopping_entries
counts["actual_compact_link_sites"] = len(sites)


def leaves(mu, nu):
    mu, nu = mu+1, nu+1
    return [(mu, nu, -mu, -nu), (nu, -mu, -nu, mu),
            (-mu, -nu, mu, nu), (-nu, mu, nu, -mu)]


def inverse_word(word):
    return tuple(-s for s in reversed(word))


def reflect_word(word):
    return tuple(-s if abs(s) == 1 else s for s in word)


path_checks = 0
planes = [(mu, nu) for mu in range(4) for nu in range(mu+1, 4)]
bivectors = {(mu, nu): mul(gamma[mu], gamma[nu]) for mu, nu in planes}
current_bivectors = {plane: mul(bivectors[plane], gamma[0]) for plane in planes}
for mu, nu in planes:
    words = leaves(mu, nu)
    expected = [inverse_word(w) for w in words] if mu == 0 else words
    assert sorted(map(reflect_word, words)) == sorted(expected)
    path_checks += len(words)
counts["noncommuting_clover_path_identities"] = path_checks


def loop(gauge, base, word):
    value = quaternions[0]
    x = base
    for step in word:
        mu, direction = abs(step)-1, 1 if step > 0 else -1
        value = qmul(value, transport(gauge, x, mu, direction))
        x = shifted(x, mu, direction)
    assert x == base
    return value


def curvature(gauge, x, mu, nu):
    values = [loop(gauge, x, word) for word in leaves(mu, nu)]
    # (U-U^{-1})/8 = (q_a/2) T_a for each leaf.
    return tuple(sum(v[color+1] for v in values)/2 for color in range(3))


original_curvature = {(x, mu, nu): curvature(links, x, mu, nu)
                      for x in sites for mu, nu in planes}
changed_curvature = {(x, mu, nu): curvature(reflected_links, x, mu, nu)
                     for x in sites for mu, nu in planes}
for x in sites:
    for mu, nu in planes:
        sign = -1 if mu == 0 else 1
        assert changed_curvature[x, mu, nu] == tuple(sign * q for q in original_curvature[reflected(x), mu, nu])
counts["literal_compact_clover_color_equalities"] = len(sites) * len(planes) * 3


def source_row(curvatures, x, selected_planes):
    return mat([[sum((bivectors[mu, nu][a][b] * curvatures[x, mu, nu][color]
                     for mu, nu in selected_planes), Q())
                 for b in range(4) for color in range(3)] for a in range(4)])


source_checks = 0
for x in sites:
    electric = source_row(original_curvature, x, [(0, i) for i in range(1, 4)])
    magnetic = source_row(original_curvature, x, [(i, j) for i in range(1, 4) for j in range(i+1, 4)])
    electric_changed = source_row(changed_curvature, x, [(0, i) for i in range(1, 4)])
    magnetic_changed = source_row(changed_curvature, x, [(i, j) for i in range(1, 4) for j in range(i+1, 4)])
    electric_at_reflection = source_row(original_curvature, reflected(x), [(0, i) for i in range(1, 4)])
    magnetic_at_reflection = source_row(original_curvature, reflected(x), [(i, j) for i in range(1, 4) for j in range(i+1, 4)])
    for changed, original in [(electric_changed, electric_at_reflection),
                              (magnetic_changed, magnetic_at_reflection)]:
        assert mul(changed, reflection12) == mul(reflection, original)
        source_checks += 48
    literal_t = mat([[sum((gamma[i][a][b] * original_curvature[x, 0, i][color]
                           for i in range(1, 4)), Q())
                      for b in range(4) for color in range(3)] for a in range(4)])
    literal_s = mat([[sum((current_bivectors[mu, nu][a][b] *
                            original_curvature[x, mu, nu][color]
                           for mu, nu in planes), Q())
                      for b in range(4) for color in range(3)] for a in range(4)])
    assert literal_t == mul(gamma[0], electric)
    assert literal_s == add(mul(gamma[0], add(electric, magnetic)), scale(literal_t, -2))
    source_checks += 96
counts["complete_spin_color_source_equalities"] = source_checks

seam_counts = 0
for n in (3, 4, 6, 8, 12):
    for t in range(n):
        sign_t = 1 if t == 0 else -1
        for step in (-1, 1):
            next_t = (t+step) % n
            left = (-1 if (step == 1 and t == n-1) or (step == -1 and t == 0) else 1) * (1 if next_t == 0 else -1)
            rt = (-t) % n
            right = sign_t * (-1 if (-step == 1 and rt == n-1) or (-step == -1 and rt == 0) else 1)
            assert left == right
            seam_counts += 1
counts["independent_thermal_seam_checks"] = seam_counts

# Finite complete spinor/transfer-word algebra, not a physical ensemble.
eigenvalues = [F(1, 2), F(2, 3), F(3, 4), F(4, 5)]
transfer = diag(eigenvalues)
def marked(seed):
    return mat([[Q(F(((seed+3*i+5*j) % 11)-5, 7),
                   F(((2*seed+7*i+j) % 13)-6, 11))
                 for j in range(4)] for i in range(4)])
electric_marks = [marked(17+a) for a in range(4)]
magnetic_marks = [marked(43+a) for a in range(4)]
full_marks = [add(a,b) for a,b in zip(electric_marks, magnetic_marks)]
point_marks = [add(marked(71+a), marked(101+a)) for a in range(4)]
def ell(matrix, second=False):
    return trace(mul(mul(charge, gamma[0]) if second else charge, matrix))
N = 12
Z = sum(x**N for x in eigenvalues)
transfer_powers = {n: power(transfer, n) for n in range(N+1)}
def correlator(marks, t):
    return mat([[trace(mul(mul(mul(transfer_powers[N-t-2], marks[a]),
                               transfer_powers[t-2]), point_marks[b]))/Z
                 for b in range(4)] for a in range(4)])
def spectral_matrix(marks, r, s):
    return mat([[marks[a][r][s]*point_marks[b][s][r]
                 for b in range(4)] for a in range(4)])
spectral = {name:{(r,s):spectral_matrix(marks,r,s)
                  for r,s in product(range(4), repeat=2)}
            for name,marks in [("full",full_marks),("electric",electric_marks),("magnetic",magnetic_marks)]}
spectral_traces = {name:{pair:(ell(value),ell(value,True)) for pair,value in entries.items()}
                   for name,entries in spectral.items()}
word_checks = derivative_checks = determinant_checks = 0
for t in range(4,N-3):
    values, differences = {}, {}
    for name,marks in [("full",full_marks),("electric",electric_marks),("magnetic",magnetic_marks)]:
        value = correlator(marks,t)
        difference = scale(add(correlator(marks,t+1),scale(correlator(marks,t-1),-1)),F(1,2))
        direct_sum = mat([[sum((eigenvalues[r]**(N-t-2)*eigenvalues[s]**(t-2)*
                               spectral[name][r,s][a][b] for r,s in product(range(4),repeat=2)),Q())/Z
                           for b in range(4)] for a in range(4)])
        derivative_sum = mat([[sum((eigenvalues[r]**(N-t-3)*eigenvalues[s]**(t-3)*
                                   (eigenvalues[s]**2-eigenvalues[r]**2)*
                                   spectral[name][r,s][a][b] for r,s in product(range(4),repeat=2)),Q())/(2*Z)
                               for b in range(4)] for a in range(4)])
        commutators = [add(mul(a,transfer_powers[2]),scale(mul(transfer_powers[2],a),-1)) for a in marks]
        commutator_value = mat([[trace(mul(mul(mul(transfer_powers[N-t-3],commutators[a]),
                                              transfer_powers[t-3]),point_marks[b]))/(2*Z)
                                for b in range(4)] for a in range(4)])
        assert value == direct_sum
        assert difference == derivative_sum == commutator_value
        word_checks += 16
        derivative_checks += 32
        values[name] = [ell(value),ell(value,True)]
        differences[name] = [ell(difference),ell(difference,True)]
    delta = values["full"][0]*differences["electric"][0]-values["full"][1]*differences["electric"][1]
    numerator = differences["full"][0]*differences["electric"][1]-differences["full"][1]*differences["electric"][0]
    spectral_delta = spectral_numerator = Q()
    for r,s,u,v in product(range(4),repeat=4):
        f0,f1 = spectral_traces["full"][r,s]
        e0,e1 = spectral_traces["electric"][u,v]
        common = eigenvalues[u]**(N-t-3)*eigenvalues[v]**(t-3)*(eigenvalues[v]**2-eigenvalues[u]**2)
        spectral_delta += eigenvalues[r]**(N-t-2)*eigenvalues[s]**(t-2)*common*(f0*e0-f1*e1)/(2*Z**2)
        spectral_numerator += eigenvalues[r]**(N-t-3)*eigenvalues[s]**(t-3)*(eigenvalues[s]**2-eigenvalues[r]**2)*common*(f0*e1-f1*e0)/(4*Z**2)
    assert delta == spectral_delta
    assert numerator == spectral_numerator
    assert delta and numerator
    determinant_checks += 2
counts["full_spinor_transfer_entries"] = word_checks
counts["central_difference_and_commutator_entries"] = derivative_checks
counts["full_spectral_determinants"] = determinant_checks

# Complete 64-state Fock algebra for six complex / twelve Majorana modes.
def m2(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def a2(a,b):
    return tuple(tuple(a[i][j]+b[i][j] for j in range(2)) for i in range(2))
def s2(a,c):
    return tuple(tuple(c*x for x in row) for row in a)
unit2=((F(1),F(0)),(F(0),F(1)))
zero2=s2(unit2,0)
def p2(a,n):
    result=unit2
    for _ in range(n): result=m2(result,a)
    return result
def tr2(a): return a[0][0]+a[1][1]
def nonnegative2(a):
    assert a[0][1]==a[1][0]
    return a[0][0]>=0 and a[1][1]>=0 and a[0][0]*a[1][1]-a[0][1]**2>=0
def sqrt_upper(q):
    assert q>=0
    denominator=10**40
    floor=isqrt((q.numerator*denominator**2)//q.denominator)
    upper=F(floor+1,denominator)
    assert upper**2>=q
    return upper
def trace_norm_upper(a):
    assert a[0][1]==a[1][0]
    return max(abs(tr2(a)),sqrt_upper((a[0][0]-a[1][1])**2+4*a[0][1]**2))
masses=(F(-3,4),F(-1,3),F(0),F(2,5))
occupations=list(range(64))
density_count=state_count=sharp_count=0
for mass in masses:
    cap=F(6)/(1+mass)
    for mask in occupations:
        unused=[1+mass+F(i) for i in range(6) if not (mask>>i)&1]
        middle=prod(unused,start=F(1))
        derivative=middle*sum((1/q for q in unused),F(0))
        assert 0<=derivative<=cap*middle
        density_count+=1
    blocks=[]
    for block in range(32):
        roots=(1+F(block%3,5),1+F(block%5,7))
        T=((roots[0]**2,F(0)),(F(0),roots[1]**2))
        A=s2(((F(1,4),F(1,8)),(F(1,8),F(3,4))),cap)
        root=((roots[0],F(0)),(F(0),roots[1]))
        derivative=m2(m2(root,A),root)
        assert nonnegative2(derivative)
        assert nonnegative2(a2(s2(T,cap),s2(derivative,-1)))
        blocks.append((T,root,A,derivative))
    for time_period in (1,2,3,6):
        powers=[p2(T,time_period) for T,root,A,derivative in blocks]
        derivatives=[]
        for T,root,A,derivative in blocks:
            result=zero2
            for j in range(time_period):
                result=a2(result,m2(m2(p2(T,j),derivative),p2(T,time_period-1-j)))
            derivatives.append(result)
        partition=sum(map(tr2,powers))
        partition_derivative=sum(map(tr2,derivatives))
        mean=partition_derivative/(time_period*partition)
        assert 0<=mean<=cap
        state_derivative=[]
        sandwich_derivative=[]
        variance=F(0)
        for (T,root,A,derivative),R,Rprime in zip(blocks,powers,derivatives):
            centered=a2(A,s2(unit2,-mean))
            normalized=a2(s2(Rprime,1/partition),s2(R,-partition_derivative/partition**2))
            state_derivative.append(normalized)
            assembled=zero2
            for j in range(time_period):
                left=m2(p2(T,j),root)
                right=m2(p2(T,time_period-1-j),root)
                assembled=a2(assembled,m2(m2(left,centered),right))
            sandwich_derivative.append(s2(assembled,1/partition))
            variance+=tr2(m2(R,m2(centered,centered)))/partition
        assert state_derivative==sandwich_derivative
        assert sum(map(tr2,state_derivative))==0
        assert 0<=variance<=cap**2/4
        norm_upper=sum(map(trace_norm_upper,state_derivative))
        assert 0<norm_upper<=time_period*cap/2
        state_count+=1
        # All 64 states retained; this saturates the general interval constant.
        diagonal=[F(time_period,64)*(cap if (mask&1)==0 else F(0))-F(time_period,128)*cap for mask in occupations]
        assert all(isinstance(value,F) for value in diagonal)
        assert sum(diagonal)==0
        assert sum(map(abs,diagonal))==time_period*cap/2
        sharp_count+=1
counts["full_fock_occupation_mass_order_checks"]=density_count
counts["full_fock_states_per_response_case"]=64
counts["noncommuting_full_state_response_cases"]=state_count
counts["sharp_interval_factor_half_cases"]=sharp_count

here=Path(__file__).resolve().parent
proofs=["physical_ward_reflection_and_spectrum.md","thermal_state_mass_response.md"]
certificate={
    "task":"stage41-physical-20261125",
    "input_commit":"2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb",
    "human_operator":"Li Botao",
    "author":"ChatGPT, GPT-6 Astra Pro, /root/mass",
    "arithmetic":"fractions.Fraction and exact Gaussian rationals; no floating point",
    "status":"passed",
    "counts":counts,
    "proof_sha256":{name:hashlib.sha256((here/name).read_bytes()).hexdigest() for name in proofs},
    "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "scope":[
        "Exact actual Wilson spin, color, link, seam and clover transformation identities on the complete stated rational-link lattice.",
        "Complete finite spinor and transfer-word algebra; its transfer matrices are auxiliary algebra checks, not the interacting Wilson integral.",
        "All 64 Fock occupations are included in the canonical middle-factor checks and full-state response checks.",
        "The 64-state positive-transfer velocity examples test the general exact inequality and its constant, not a physical gauge transfer or mass trajectory.",
        "No physical spectral sum, Ward determinant sign, shifted critical interval, repeated physical membership or milestone completion is certified."
    ],
}
print(json.dumps(certificate,indent=2,sort_keys=True))
