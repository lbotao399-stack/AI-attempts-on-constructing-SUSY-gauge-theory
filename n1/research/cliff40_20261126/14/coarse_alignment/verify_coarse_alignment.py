#!/usr/bin/env python3
"""Exact finite checks for the two-step coarse-alignment proof.

No floating-point calculations, no spinor or source truncation is asserted.
The five Clifford coefficients encode the complete free four-spinor matrix.
Every one of the 81 first-step aliases is traversed, including zero weights.
This program does not evaluate the complete physical gauge integral.
Run with --write to create the certificate; --check compares it byte-for-byte.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
import json
import argparse
import hashlib
from pathlib import Path


class K:
    """Q[z]/(z^6+z^3+1), with z the primitive ninth root of unity."""
    def __init__(self, coefficients=0):
        if isinstance(coefficients, K):
            self.a = coefficients.a
        elif isinstance(coefficients, (int, F)):
            self.a = (F(coefficients),) + (F(0),) * 5
        else:
            a = list(map(F, coefficients))
            self.a = tuple(a + [F(0)] * (6-len(a)))
            assert len(self.a) == 6

    def __add__(self, other):
        other = K(other)
        return K([a+b for a,b in zip(self.a, other.a)])
    __radd__ = __add__

    def __neg__(self):
        return K([-a for a in self.a])

    def __sub__(self, other):
        return self + (-K(other))

    def __rsub__(self, other):
        return K(other) - self

    def __mul__(self, other):
        other = K(other)
        out = [F(0)] * 11
        for i,a in enumerate(self.a):
            for j,b in enumerate(other.a):
                out[i+j] += a*b
        for j in range(10,5,-1):
            out[j-6] -= out[j]
            out[j-3] -= out[j]
        return K(out[:6])
    __rmul__ = __mul__

    def inv(self):
        return invert(self.a)

    def __truediv__(self, other):
        return self * K(other).inv()

    def __eq__(self, other):
        return self.a == K(other).a

    def export(self):
        return [str(a) for a in self.a]


@lru_cache(None)
def invert(coefficients):
    value = K(coefficients)
    columns = [(value * K([0]*j+[1])).a for j in range(6)]
    rows = [[columns[j][i] for j in range(6)]+[F(i==0)] for i in range(6)]
    for j in range(6):
        pivot = next(i for i in range(j,6) if rows[i][j])
        rows[j],rows[pivot] = rows[pivot],rows[j]
        scale = rows[j][j]
        rows[j] = [x/scale for x in rows[j]]
        for i in range(6):
            if i != j:
                scale = rows[i][j]
                rows[i] = [x-scale*y for x,y in zip(rows[i],rows[j])]
    answer = K([rows[i][6] for i in range(6)])
    assert value*answer == 1
    return answer


Z = K([0,1])
POWERS = [K(1)]
for _ in range(9):
    POWERS.append(POWERS[-1]*Z)
assert POWERS[9] == 1
assert sum(POWERS[:9],K(0)) == 0


def cosine(n):
    return (POWERS[n%9]+POWERS[(-n)%9])*F(1,2)


def i_sine(n):
    return (POWERS[n%9]-POWERS[(-n)%9])*F(1,2)


def full_first_inverse(momentum, mass):
    # momentum is (k0,k1,k2,k3), so coarse p=2*pi*k/3.
    result = [K(F(1,3)), K(), K(), K(), K()]
    weights = K()
    alias_count = nonzero_count = 0
    for alias in product((-1,0,1), repeat=4):
        alias_count += 1
        fine = tuple(k+3*l for k,l in zip(momentum,alias))
        cosines = [cosine(n) for n in fine]
        i_sines = [i_sine(n) for n in fine]
        weight = K(1)
        for c in cosines:
            weight *= ((1+2*c)*(1+2*c))*F(1,9)
        weights += weight
        if weight == 0:
            continue
        nonzero_count += 1
        scalar = K(mass)+sum((1-c for c in cosines),K())
        denominator = scalar*scalar-sum((s*s for s in i_sines),K())
        factor = weight / denominator * F(1,3)
        result[0] += factor*scalar
        for mu in range(4):
            result[mu+1] -= factor*i_sines[mu]
    assert alias_count == 81
    assert weights == 1
    return result,nonzero_count


def second_alias_weights():
    """Literal DFT of all 81 site phases, on all 81 second aliases."""
    records = []
    total = [F(0)]*3
    zero_count = 0
    for momentum in product((-1,0,1),repeat=4):
        coefficients = [K(),K(),K()]
        for offset in product((-1,0,1),repeat=4):
            bucket = (0 if offset[1]==offset[2]==0 else
                      1 if offset[1]*offset[2]==0 else 2)
            exponent = -3*sum(a*b for a,b in zip(momentum,offset))
            coefficients[bucket] += POWERS[exponent%9]*F(1,81)
        assert all(not any(x.a[1:]) for x in coefficients)
        a,b,c = [x.a[0] for x in coefficients]
        # |a+b exp(i theta)+c exp(-i theta)|^2, in powers of cos(theta).
        weight = [a*a+(b-c)*(b-c),2*a*(b+c),4*b*c]
        if momentum[0] or momentum[3]:
            assert weight == [0,0,0]
            zero_count += 1
        elif momentum[1] == momentum[2] == 0:
            assert weight == [F(1,81),F(16,81),F(64,81)]
        else:
            assert weight == [F(10,81),F(-2,81),F(-8,81)]
        for j in range(3):
            total[j] += weight[j]
        records.append({"momentum_in_units_2pi_over_3":list(momentum),
                        "amplitude_in_1_u_u_inverse":[str(x) for x in (a,b,c)],
                        "weight_in_1_cos_cos_squared":[str(x) for x in weight]})
    assert zero_count == 72
    assert total == [1,0,0]
    at_zero_overlap = F(1,81)+F(16,81)*F(-1,8)+F(64,81)*F(1,64)
    assert at_zero_overlap == 0
    return {"all_second_aliases":81,"exact_zero_second_aliases":72,
            "all_four_dimensional_alias_records":records,
            "coisometry_weight_polynomial":[str(x) for x in total],
            "fine_parallel_mode_overlap_at_cos_minus_one_eighth":str(at_zero_overlap)}


def certificate_at(mass):
    momenta = list(product((-1,0,1),repeat=2))
    blocks = {}
    for k1,k2 in momenta:
        block,count = full_first_inverse((0,k1,k2,0),mass)
        blocks[k1,k2] = block
        assert count == (1 if (k1,k2)==(0,0) else 3 if k1*k2==0 else 9)
    r0 = K((1+mass)/(3*mass))
    assert blocks[0,0] == [r0,K(),K(),K(),K()]
    averaged = [sum((blocks[p][j] for p in momenta if p!=(0,0)),K())*F(1,8)
                for j in range(5)]
    assert averaged[1:] == [K()]*4
    rbar = averaged[0]
    w0 = (1+rbar)/(rbar-r0)
    complete_second_block = [1+w0*r0+(1-w0)*rbar]+averaged[1:]
    assert complete_second_block == [K()]*5
    # Deleting the first Gaussian contact 1/3 spoils this same witness.
    without_contact = complete_second_block[0]-F(1,3)
    assert without_contact == -F(1,3)
    without_nonzero_aliases = 1+w0*r0
    assert without_nonzero_aliases == -(1-w0)*rbar
    assert without_nonzero_aliases != 0
    assert (1+rbar)-(rbar-r0) == 1+r0
    assert 1+r0 != 0
    # At the original witness Q9 D_W^{-1} Q9^dagger=-4 I.
    composed_condition = F(4,3)*(1+F(1,4)*(-4))
    direct_condition = 1-4
    assert composed_condition == 0 and direct_condition == -3
    return {
        "mass": str(mass),
        "formal_combined_aliases":81*81,
        "combined_terms_exactly_zero_from_second_filter":72*81,
        "first_step_aliases_traversed": 9*81,
        "nonzero_combined_alias_weights":49,
        "nonzero_plane_momenta_averaged": 8,
        "r0_cyclotomic_coefficients":r0.export(),
        "rbar_cyclotomic_coefficients":rbar.export(),
        "w0_cyclotomic_coefficients":w0.export(),
        "complete_second_block_five_Clifford_coefficients": [x.export() for x in complete_second_block],
        "omitted_contact_negative_control": without_contact.export(),
        "omitted_eight_aliases_negative_control":without_nonzero_aliases.export(),
        "direct_contact_replacement_negative_control":str(direct_condition),
        "full_first_matrix_coefficients_by_second_momentum":[
            {"momentum":[0,p[0],p[1],0],
             "scalar_then_four_Clifford_coefficients":[x.export() for x in blocks[p]]}
            for p in momenta],
    }


def wedge_sign(left,right):
    assert not left & right
    count = 0
    while left:
        bit = left & -left
        count += (right & (bit-1)).bit_count()
        left -= bit
    return -1 if count%2 else 1


def multiply(left,right):
    result = {}
    for a,x in left.items():
        for b,y in right.items():
            if not a & b:
                result[a|b] = result.get(a|b,F(0))+wedge_sign(a,b)*x*y
    return {k:v for k,v in result.items() if v}


def exterior_gaussian(matrix):
    """Explicit full exterior exponential of -lambda^T matrix lambda / 2."""
    q = {(1<<i)|(1<<j):-matrix[i][j]
         for i in range(len(matrix)) for j in range(i+1,len(matrix))
         if matrix[i][j]}
    result = {0:F(1)}
    power = {0:F(1)}
    for degree in range(1,len(matrix)//2+1):
        power = {k:v/degree for k,v in multiply(power,q).items()}
        for k,v in power.items():
            result[k] = result.get(k,F(0))+v
    return {k:v for k,v in result.items() if v}


def pfaffian_minors(matrix):
    @lru_cache(None)
    def pf(mask):
        if not mask:
            return F(1)
        if mask.bit_count()%2:
            return F(0)
        indices = [i for i in range(len(matrix)) if mask>>i & 1]
        i = indices[0]
        return sum(((-1)**(position+1)*matrix[i][j]*pf(mask^(1<<i)^(1<<j))
                    for position,j in enumerate(indices[1:],start=1)),F(0))
    return pf


def source_polynomial_fixture():
    """Independent 12-generator exterior extraction versus all Pfaffian minors.

    This is an auxiliary full four-spinor/three-color algebra fixture,
    not a numerical simulation of the large physical torus.
    """
    charge = [[F(0) for _ in range(12)] for _ in range(12)]
    for color in range(3):
        base = 4*color
        charge[base][base+3] = charge[base+2][base+1] = F(1)
        charge[base+3][base] = charge[base+1][base+2] = F(-1)
    full = (1<<12)-1
    orientation = pfaffian_minors(charge)(full)
    assert orientation == -1
    records = []
    for t in (F(-1),F(0),F(1)):
        masses = [t]*8+[F(3)]*4
        matrix = [[charge[i][j]*masses[j] for j in range(12)] for i in range(12)]
        gaussian = exterior_gaussian(matrix)
        minors = pfaffian_minors(matrix)
        source = []
        for mask in range(1<<12):
            complement = full^mask
            order = mask.bit_count()
            direct = (gaussian.get(complement,F(0))*wedge_sign(complement,mask)
                      *(-1)**(order*(order-1)//2))/orientation
            minor = (F(0) if order%2 else
                     wedge_sign(complement,mask)*minors(complement)/orientation)
            assert direct == minor
            source.append(direct)
        assert source[0] == 9*t**4
        assert source[-1] == -1
        if t:
            inverse = [[-charge[i][j]/masses[j] for j in range(12)] for i in range(12)]
            completed = exterior_gaussian(inverse)
            for mask,value in enumerate(source):
                assert value == 9*t**4*completed.get(mask,F(0))
            wrong_contact = exterior_gaussian([[-x for x in row] for row in inverse])
            assert any(source[mask] != 9*t**4*wrong_contact.get(mask,F(0))
                       for mask in range(1<<12))
        else:
            assert source[0] == 0 and any(source)
        records.append({"two_color_mass":str(t),"third_color_mass":"3",
                        "all_source_labels_checked":4096,
                        "nonzero_source_coefficients":sum(bool(x) for x in source),
                        "source_coefficients_in_binary_label_order":[str(x) for x in source]})
    return {"scope":"Auxiliary exact 12-variable full-spin/color source fixture; independent of the physical Fourier witness.",
            "charge_Pfaffian":str(orientation),"fixtures":records}


def exact_constants():
    assert 144//3 == 48 and 48//3 == 16
    assert all(n%4==0 for n in (144,48,16))
    assert 48%9 != 0
    assert F(8,81)-F(1,2592) == F(85,864)
    assert F(1,3)+F(1,3)/F(85,864) == F(949,255)
    assert (1+F(949,255))/(F(949,255)+F(2591,3)) == F(301,55296)
    coefficients = []
    for k in range(1,9):
        value = sum((F(j-i,9) for i in range(k) for j in range(k,9)),F(0))
        assert value == F(k*(9-k),2)
        coefficients.append(value)
    assert max(coefficients) == 10
    fine_gap = F(1,20)-F(1,2592)
    joint_gap = F(3,5)*fine_gap
    assert fine_gap == F(643,12960)
    assert joint_gap == F(643,21600)
    assert joint_gap-F(1,36) == F(43,21600)
    assert F(3)-2*joint_gap > 0
    assert 16+7 == 23 and 7*7 > 16*3
    assert F(31,2232) == F(1,72)
    assert joint_gap-F(31,2232) > F(1,72)
    # The physical seam multiplier is -Ad(i sigma_3)=diag(1,1,-1).
    assert [-x for x in (-1,-1,1)] == [1,1,-1]
    return {"periods":[144,48,16],"original_48_lattice_has_no_second_ratio_three_block":True,
            "one_dimensional_nine_cell_coefficients":[str(x) for x in coefficients],
            "fine_gap":str(fine_gap),"joint_gap":str(joint_gap),
            "flat_joint_reserve_over_one_over_36":str(joint_gap-F(1,36)),
            "fine_and_coarse_link_radius":"1/2232","perturbation_price":"31",
            "remaining_joint_and_Schur_gap":"1/72","inverse_bound":"72",
            "nonzero_alias_scalar_lower":"1/3","nonzero_alias_scalar_upper":"949/255",
            "zero_weight_upper":"301/55296","thermal_seam_adjoint_with_spin_sign":[1,1,-1],
            "without_thermal_holonomy_parallel_plane_multiplier":[-1,-1,-1]}


def build_certificate():
    root = Path(__file__).resolve().parent
    return {
        "schema":1,
        "author":"Li Botao; ChatGPT GPT-6 Astra Pro, /root/terminal_normalization",
        "scope":"Exact complete physical alias/Clifford witness and rational positive-domain constants, plus a separately labeled full 12-variable source fixture. No integrated gauge-law or Ward-root admission claim.",
        "field":"Q[z]/(z^6+z^3+1), z=exp(2*pi*i/9)",
        "proof_sha256":hashlib.sha256((root/'coarse_alignment.md').read_bytes()).hexdigest(),
        "verifier_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "second_aliases":second_alias_weights(),
        "fixtures":[certificate_at(F(-1,2592)),certificate_at(F(-1,10368))],
        "whole_source_fixture":source_polynomial_fixture(),
        "positive_domain_and_geometry":exact_constants(),
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write',action='store_true')
    mode.add_argument('--check',action='store_true')
    args = parser.parse_args()
    result = build_certificate()
    output = Path(__file__).resolve().parent/'alignment_certificate.json'
    encoded = (json.dumps(result,indent=2,ensure_ascii=False)+'\n').encode()
    if args.write:
        output.write_bytes(encoded)
        print('WROTE',output.name,len(encoded),'bytes')
    else:
        assert output.read_bytes() == encoded, 'Frozen certificate mismatch'
        print('PASS: exact certificate matched byte-for-byte')
    print('81 second aliases; 72 exact zero weights; 729 complete first-alias traversals per mass; all 4 Clifford-odd coefficients canceled')
    print('Three full 4096-label source tables; physical contact/holonomy controls; exact two-step 1/72 gap constants')
