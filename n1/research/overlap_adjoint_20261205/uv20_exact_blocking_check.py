#!/usr/bin/env python3
"""Exact finite algebra controls for the actual overlap blocking proof.

The proof supplies the SU(2) Haar identity, 81-site geometry and all-volume
norm theorem analytically. Small matrices here are complete algebraic
models, not actual admitted gauge configurations or an induction proof.
The physical plus exponent and left-placed odd source signs are retained.
"""
from fractions import Fraction as R
from pathlib import Path
import argparse
import hashlib
import json
import sympy as sp


def rat(x):
    x = sp.Rational(x)
    return R(int(x.p), int(x.q))


def sign_product(a, b):
    if a & b:
        return 0
    n = 0
    while b:
        bit = b & -b
        n += (a >> bit.bit_length()).bit_count()
        b -= bit
    return -1 if n % 2 else 1


def add(a, b, c=R(1)):
    out = dict(a)
    for mask, value in b.items():
        out[mask] = out.get(mask, R(0)) + c * value
        if not out[mask]:
            del out[mask]
    return out


def scale(a, c):
    return {mask: c * value for mask, value in a.items() if c * value}


def mul(a, b):
    out = {}
    for left, lv in a.items():
        for right, rv in b.items():
            s = sign_product(left, right)
            if s:
                mask = left | right
                out[mask] = out.get(mask, R(0)) + s * lv * rv
    return {mask: value for mask, value in out.items() if value}


def deriv(a, i):
    bit = 1 << i
    return {mask ^ bit: value * (-1 if (mask & (bit - 1)).bit_count() % 2 else 1)
            for mask, value in a.items() if mask & bit}


def exp2(a):
    out = {0: R(1)}
    for mask, value in sorted(a.items()):
        assert mask.bit_count() == 2
        out = add(out, mul(out, {mask: value}))
    return out


def quad(a, offset=0, factor=R(1)):
    assert a.T == -a
    return {(1 << (i + offset)) | (1 << (j + offset)): factor * rat(a[i, j])
            for i in range(a.rows) for j in range(i + 1, a.cols) if a[i, j]}


def lin(row, offset=0):
    return {1 << (i + offset): rat(x) for i, x in enumerate(row) if x}


def integrate_first(a, n):
    # Original orientation: integral of the increasing full product is one.
    mask = (1 << n) - 1
    return {k >> n: v for k, v in a.items() if k & mask == mask}


def integrate_indices(a, indices):
    indices = tuple(indices)
    count = max([max(indices) + 1] + [mask.bit_length() for mask in a])
    order = indices + tuple(i for i in range(count) if i not in indices)
    new_index = {old: new for new, old in enumerate(order)}
    out = {}
    for mask, value in a.items():
        new_mask, s = 0, 1
        for old in range(count):
            if mask & (1 << old):
                bit = 1 << new_index[old]
                s *= sign_product(new_mask, bit)
                new_mask |= bit
        out[new_mask] = s * value
    return integrate_first(out, len(indices))


def pf(a):
    if not a.rows:
        return sp.Integer(1)
    return sum((-1) ** (j + 1) * a[0, j]
               * pf(a.extract([i for i in range(a.rows) if i not in (0, j)],
                              [i for i in range(a.rows) if i not in (0, j)]))
               for j in range(1, a.rows))


def kernel_form(charge, q, fine_offset, coarse_offset, c=R(1)):
    rows = []
    for i in range(q.rows):
        rows.append(add({1 << (coarse_offset + i): R(1)},
                        lin(q.row(i), fine_offset), R(-1)))
    out = {}
    for i in range(charge.rows):
        for j in range(i + 1, charge.cols):
            out = add(out, mul(rows[i], rows[j]), rat(charge[i, j]) / c)
    return out


def kernel(charge, q, fine_offset, coarse_offset, c=R(1)):
    return scale(exp2(kernel_form(charge, q, fine_offset, coarse_offset, c)),
                 c ** (charge.rows // 2) / rat(pf(charge)))


def sources(rows, fine_offset, source_offset):
    out = {}
    for a in range(rows.rows):
        out = add(out, mul({1 << (source_offset + a): R(1)},
                          lin(rows.row(a), fine_offset)))
    return out


class Certificate:
    def __init__(self):
        self.groups = {}

    def equal(self, name, a, b, coefficient_slots=None):
        assert a == b, (name, a, b)
        group = self.groups.setdefault(name, {'identities': 0, 'coefficient_slots': 0})
        group['identities'] += 1
        if coefficient_slots is not None:
            group['coefficient_slots'] += coefficient_slots


def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (a0*b0-a1*b1-a2*b2-a3*b3,
            a0*b1+a1*b0+a2*b3-a3*b2,
            a0*b2-a1*b3+a2*b0+a3*b1,
            a0*b3+a1*b2-a2*b1+a3*b0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).with_name('uv20_exact_blocking_receipt.json'))
    args = parser.parse_args()
    check = Certificate()
    # Literal donor spin charge; each complete physical even lattice has Pf(C)=1.
    charge = sp.Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]])
    fine_charge = sp.diag(charge, charge)
    chir = sp.diag(1,1,-1,-1)
    fine_chir = sp.diag(chir, chir)
    q = sp.Matrix.hstack(sp.eye(4)*sp.Rational(3,5),
                         sp.eye(4)*sp.Rational(4,5))
    p = q.T*q
    check.equal('charge_and_average', q*q.T, sp.eye(4))
    check.equal('charge_and_average', q*fine_charge.inv()*q.T, charge.inv())
    check.equal('charge_and_average', q*fine_chir, chir*q)
    check.equal('charge_and_average', p*p, p)
    check.equal('charge_and_average', pf(fine_charge), sp.Integer(1))
    check.equal('physical_81_site_normalization', 81*R(1,9)**2, R(1))
    check.equal('physical_81_site_normalization', R(27,81**2), R(1,9**2*3))
    check.equal('physical_81_site_normalization', 4*81-4, 320)

    # y=sqrt(3)chi is only a checker coordinate change: its Berezin
    # Jacobian 3^(nc/2) cancels the physical kernel factor3^(-nc/2).
    # The original physical mean remains Qlambda/sqrt(3), covariance-C^-1/3.
    k = kernel(charge, q, 0, 8)
    check.equal('normalized_plus_kernel', integrate_indices(k, range(8,12)), {0:R(1)}, 256)
    d = sp.diag(0,0,1,1,1,1,1,1)
    check.equal('algebraic_GW_control', fine_chir*d+d*fine_chir,
                2*d*fine_chir*d)
    check.equal('algebraic_GW_control', fine_charge*d, -(fine_charge*d).T)
    rows = sp.zeros(4,8)
    for a,(i,j,coefficient) in enumerate([(0,4,R(1,2)),(1,5,R(1,3)),
                                         (2,6,R(-1,5)),(3,7,R(1,7))]):
        rows[a,i] = 1
        rows[a,j] = sp.Rational(coefficient.numerator,coefficient.denominator)
    source_records = []
    for m in [R(0),R(1,7),R(2,3)]:
        dm = sp.Rational(m.numerator,m.denominator)*sp.eye(8)+(1-sp.Rational(m.numerator,m.denominator))*d
        g = (dm+p).inv()  # Only the selected invertible algebraic control.
        rho = exp2(quad(fine_charge*dm))
        full = mul(k,exp2(add(quad(fine_charge*dm),sources(rows,0,12))))
        blocked = integrate_first(full,8)
        coarse = sp.eye(4)-q*g*q.T
        expected_form = quad(charge*coarse)
        expected_form = add(expected_form,sources(rows*g*q.T,0,4))
        expected_form = add(expected_form,quad(rows*g*fine_charge.inv()*rows.T,4))
        expected = scale(exp2(expected_form),rat(pf(fine_charge*(dm+p)))/rat(pf(charge)))
        check.equal('complete_plus_source_Schur_control',blocked,expected,256)
        transported = integrate_first(blocked,4)
        direct = integrate_first(exp2(add(quad(fine_charge*dm),sources(rows,0,8))),8)
        check.equal('all_original_source_coefficients',transported,direct,16)
        if m==0:
            check.equal('saturation_negative_control',direct.get(0,R(0)),R(0))
            assert direct.get(15,R(0)) != 0
            check.equal('saturation_negative_control',bool(direct.get(15,R(0))),True)
        source_records.append({'m':str(m),'vacuum':str(direct.get(0,R(0))),
                               'four_source':str(direct.get(15,R(0)))})

        # Complete overlap axial generator, including a synthetic index2
        # block. This is not asserted to come from an admitted gauge field.
        axial = fine_chir*(sp.eye(8)-d)
        correction = q*fine_chir*d
        mass_matrix = fine_charge*(sp.eye(8)-d)*fine_chir*(sp.eye(8)-d)
        mass_poly = quad(mass_matrix,factor=2*m)
        check.equal('algebraic_GW_mass_identity', axial.T*fine_charge*dm+fine_charge*dm*axial,
                    2*sp.Rational(m.numerator,m.denominator)*mass_matrix)
        for mask in range(256):
            spectator = {mask:R(1)}
            density = mul(rho,spectator)
            rho_b = integrate_first(mul(k,density),8)
            fine_div = scale(density,rat(sp.trace(axial)))
            fine_div = add(fine_div,mul(mass_poly,density),R(-1))
            variation = {}
            for i in range(8):
                variation = add(variation,mul(lin(axial.row(i)),deriv(spectator,i)))
            fine_div = add(fine_div,mul(rho,variation),R(-1))
            rhs = integrate_first(mul(k,fine_div),8)
            lhs = {}
            for a in range(4):
                direct_current = integrate_first(mul(k,mul(lin((q*axial).row(a)),density)),8)
                current = mul(lin(chir.row(a)),rho_b)
                for j in range(4):
                    current = add(current,deriv(rho_b,j),-rat((chir*charge.inv())[a,j]))
                correction_current = integrate_first(mul(k,mul(lin(correction.row(a)),density)),8)
                current = add(current,correction_current,R(-1))
                check.equal('all_spectator_axial_current',current,direct_current,16)
                lhs = add(lhs,deriv(current,a))
            check.equal('all_spectator_axial_divergence',lhs,rhs,16)

    # Singular fine-lift control: D=0 and Q^TQ has rank4<8.
    check.equal('singular_fine_lift_control',p.det(),sp.Integer(0))
    check.equal('singular_fine_lift_control',integrate_first(k,8),{})
    saturated = integrate_first(mul(k,{255:R(1)}),8)
    check.equal('singular_fine_lift_control',integrate_first(saturated,4),{0:R(1)})

    # Exact plus-sign composition in rational coordinates. For two physical
    # factor3 blocks y1=sqrt(3)chi1, y2=3chi2: covariance prices are1 and3,
    # so the composed y2 covariance price4 is the physical c9=4/9.
    pair = sp.Matrix([[0,1],[-1,0]])
    k1 = kernel(pair,sp.eye(2),0,2,R(1))
    k2 = kernel(pair,sp.eye(2),2,4,R(3))
    chain = mul(k1,k2)
    composed = integrate_indices(chain,[2,3])
    direct = kernel(pair,sp.eye(2),0,2,R(4))
    check.equal('two_step_complete_kernel',composed,direct,16)
    check.equal('two_step_complete_kernel',R(4,9),(1-R(1,9))/2)
    tagged = mul(chain,exp2(add(sources(sp.eye(2),2,6),sources(sp.eye(2),4,8))))
    tagged_out = integrate_indices(tagged,[2,3,4,5])
    tagged_form = add(sources(sp.eye(2),0,2),sources(sp.eye(2),0,4))
    tagged_form = add(tagged_form,quad(pair.inv(),2))
    tagged_form = add(tagged_form,quad(4*pair.inv(),4))
    for a in range(2):
        for b in range(2):
            tagged_form = add(tagged_form,mul({1<<(2+a):R(1)},{1<<(4+b):R(1)}),rat(pair.inv()[a,b]))
    check.equal('intermediate_scale_source_contacts',tagged_out,exp2(tagged_form),64)

    c=R(0)
    for j in range(1,13):
        c=R(1,3)+c/3
        check.equal('contact_recurrence',c,(1-R(1,3**j))/2)
    check.equal('conditional_reference_covariance',(2*sp.eye(8)+p).inv(),sp.eye(8)/2-p/6)
    check.equal('conditional_reference_covariance',q*(2*sp.eye(8)+p).inv(),q/3)
    check.equal('conditional_reference_covariance',q*(2*sp.eye(8)+p).inv()*q.T,sp.eye(4)/3)
    check.equal('radius2_exact_inequalities',R(4,3)<R(36,25),True)
    check.equal('radius2_exact_inequalities',R(1,2)<R(9,16),True)
    check.equal('radius2_exact_inequalities',R(6,5)+R(3,4)<2,True)

    # Noncommuting actual SU(2) quaternion subgroup: a finite coordinate
    # bijection check, not a replacement for the continuous Haar proof.
    units=[]
    for i in range(4):
        for sign in (-1,1):
            z=[0,0,0,0];z[i]=sign;units.append(tuple(z))
    for coarse in units:
        count=0
        for first in units:
            for second in units:
                product=qmul(first,second)
                inverse=(product[0],-product[1],-product[2],-product[3])
                last=qmul(inverse,coarse)
                assert last in units
                check.equal('ordered_SU2_subgroup_fiber',qmul(qmul(first,second),last),coarse)
                count+=1
        check.equal('reference_fiber_cardinality',count,64)
    check.equal('noncommuting_edge_control',qmul((0,1,0,0),(0,0,1,0)),(0,0,0,1))
    check.equal('noncommuting_edge_control',qmul((0,0,1,0),(0,1,0,0)),(0,0,0,-1))

    here=Path(__file__).resolve().parent
    files=['uv20_exact_blocking.md','uv20_joint_density_norm.md','uv20_source_pins.json',Path(__file__).name]
    receipt={
        'date':'2026-12-05','timezone':'Asia/Shanghai','author':'ChatGPT GPT-6 Astra Pro /root/overlap_uv20',
        'human_operator':'Li Botao','input_main':'cb21183508cb783bdaf09cd3ba66e7a25328bf19',
        'route':'adjoint_overlap','proposed_gates':['C05','C06','C10'],
        'arithmetic':'Exact fractions and symbolic rational matrices; no floating-point tolerance.',
        'groups':check.groups,'total_polynomial_or_scalar_identities':sum(x['identities'] for x in check.groups.values()),
        'coefficient_slots':sum(x['coefficient_slots'] for x in check.groups.values()),
        'source_controls':source_records,
        'source_pins':json.loads((here/'uv20_source_pins.json').read_text())['sources'],
        'scope':'Small complete algebraic models and noncommuting SU(2) subgroup coordinate checks. The analytic proof supplies actual81-site geometry, full continuous Haar disintegration and volume-independent norm contraction. No physical fine inverse, admitted index2 example, Lean build, reflection positivity or continuum induction is certified.',
        'files':[{'path':p,'sha256':hashlib.sha256((here/p).read_bytes()).hexdigest()} for p in files]
    }
    args.output.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'passed':True,'identities':receipt['total_polynomial_or_scalar_identities'],
                      'coefficient_slots':receipt['coefficient_slots'],'groups':check.groups},indent=2))


if __name__=='__main__':
    main()
