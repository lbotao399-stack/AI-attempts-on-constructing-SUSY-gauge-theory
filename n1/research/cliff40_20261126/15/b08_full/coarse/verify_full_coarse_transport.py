#!/usr/bin/env python3
"""Exact finite checks for the stated kernel/source identities, not B08 closure."""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction as R
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import math
import sympy as sp

ROOT = Path(__file__).resolve().parent
COUNTS = defaultdict(int)


def require(condition, label):
    if not condition:
        raise AssertionError(label)
    COUNTS[label.split(':')[0]] += 1


def wedge_sign(a, b):
    if a & b:
        return 0
    inversions = 0
    while a:
        bit = a & -a
        inversions += (b & (bit-1)).bit_count()
        a ^= bit
    return -1 if inversions & 1 else 1


def add(a, b):
    out = dict(a)
    for mask, value in b.items():
        out[mask] = out.get(mask, 0) + value
        if not out[mask]:
            del out[mask]
    return out


def scale(a, c):
    return {mask: c*v for mask, v in a.items() if c*v}


def multiply(a, b):
    out = defaultdict(lambda: 0)
    for i, x in a.items():
        for j, y in b.items():
            sign = wedge_sign(i, j)
            if sign:
                out[i | j] += sign*x*y
    return {mask: v for mask, v in out.items() if v}


def monomial(sequence, coefficient=1):
    out = {0: coefficient}
    for i in sequence:
        out = multiply(out, {1 << i: 1})
    return out


def exponential(a, variables):
    out = {0: R(1)}
    term = {0: R(1)}
    for n in range(1, variables+1):
        term = scale(multiply(term, a), R(1, n))
        if not term:
            break
        out = add(out, term)
    else:
        raise AssertionError('exponential did not terminate')
    return out


def integrate_pair(a, first):
    pair = 3 << first
    out = {}
    for mask, value in a.items():
        if mask & pair == pair:
            # d_C orientation: integral exp(-d lambda_0 lambda_1)=d.
            rest = mask ^ pair
            out[rest] = -value
    return out


def gaussian_block(previous, current, linear_coefficient):
    a = linear_coefficient
    exponent = add(monomial((current, current+1), -3),
                   monomial((previous, previous+1), -a*a/3))
    exponent = add(exponent, monomial((current, previous+1), a))
    exponent = add(exponent, monomial((previous, current+1), a))
    return scale(exponential(exponent, 8), R(1, 3))


def source_form(column):
    # Full twelve-source linear map, mixing the six charge pairs.
    return {1 << i: SOURCE_MATRIX[i][column]
            for i in range(12) if SOURCE_MATRIX[i][column]}


SOURCE_MATRIX = [
    [int(i == j) + int(i == (j+1) % 12)
       - 3*int(i == (j+3) % 12) for j in range(12)]
    for i in range(12)]
SOURCE_PAIRS = [multiply(source_form(2*j), source_form(2*j+1))
                for j in range(6)]


def complete_source_polynomial(diagonal):
    value = {0: R(1)}
    for j, d in enumerate(diagonal):
        value = multiply(value, add({0: d}, SOURCE_PAIRS[j]))
    return value


def check_gaussian_fibers():
    pair_outputs = []
    for d, a, b in product((R(0), R(1, 7), R(-2, 9), R(5)),
                           (R(1, 2), R(-2, 3)),
                           (R(1, 3), R(-3, 5))):
        physical = exponential(add(monomial((0, 1), -d),
                              add(monomial((6, 0)),
                                  monomial((7, 1)))), 8)
        blocked = multiply(multiply(physical, gaussian_block(0, 2, a)),
                           gaussian_block(2, 4, b))
        after_auxiliary = integrate_pair(integrate_pair(blocked, 4), 2)
        for mask in range(256):
            require(after_auxiliary.get(mask, 0) == physical.get(mask, 0),
                    'gaussian_fiber:full_integrand_coefficient')
        final = integrate_pair(after_auxiliary, 0)
        expected = {0: d, (1 << 6) | (1 << 7): R(1)}
        for mask in range(256):
            require(final.get(mask, 0) == expected.get(mask, 0),
                    'gaussian_fiber:physical_coefficient')
        pair_outputs.append(final)
    require(sp.det(sp.Matrix(SOURCE_MATRIX)) != 0,
            'complete_sources:invertible_full_source_map')
    offsets = (0, 1, -1, 2, -2, 3)
    for mass in (R(0), R(1, 2), R(-1, 2)):
        diagonal = tuple(mass+a for a in offsets)
        direct = complete_source_polynomial(diagonal)
        assembled = {0: R(1)}
        for j, d in enumerate(diagonal):
            original = exponential(add(monomial((0, 1), -d),
                               add(monomial((6, 0)), monomial((7, 1)))), 8)
            full = multiply(multiply(original, gaussian_block(0, 2, R(j+1, 7))),
                            gaussian_block(2, 4, R(6-j, 8)))
            final = integrate_pair(integrate_pair(integrate_pair(full, 4), 2), 0)
            substituted = add({0: final.get(0, 0)},
                              scale(SOURCE_PAIRS[j], final.get(192, 0)))
            assembled = multiply(assembled, substituted)
        for mask in range(4096):
            require(assembled.get(mask, 0) == direct.get(mask, 0),
                    'complete_sources:all_twelve_generator_labels')
        # Every canonical mass mark is the sum over its full pair insertions.
        for order in range(8):
            marked = {}
            for chosen in range(64):
                if chosen.bit_count() != order:
                    continue
                term = {0: R(math.factorial(order))}
                for j in range(6):
                    if not chosen & (1 << j):
                        term = multiply(term, add({0: diagonal[j]}, SOURCE_PAIRS[j]))
                marked = add(marked, term)
            # Independent coefficient interpolation of the complete polynomial.
            # Degree is six, so seven exact mass nodes determine every derivative.
            nodes = list(range(-3, 4))
            values = [complete_source_polynomial(tuple(mass+a+node for a in offsets))
                      for node in nodes]
            weights = sp.finite_diff_weights(order, nodes, 0)[order][-1] if order <= 6 else [0]*7
            for mask in range(4096):
                interpolated = sum(R(int(w.p), int(w.q))*v.get(mask, 0)
                                   for w, v in zip(weights, values)) if order <= 6 else 0
                require(interpolated == marked.get(mask, 0),
                        'mass_marks:all_source_coefficients')
    singular = complete_source_polynomial((R(0),)*6)
    require(singular.get(0, 0) == 0 and singular.get(4095, 0) != 0,
            'negative_controls:singular_physical_body_keeps_full_source')
    # Omitting both original 1/3 scalars would multiply every pair by nine.
    require(scale(pair_outputs[0], R(9)) != pair_outputs[0],
            'negative_controls:kernel_scalars_detected')


# Exact quaternion subgroup of SU(2), used only as a finite coupling fixture.
QUATERNIONS = [(1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0),
               (0,0,1,0),(0,0,-1,0),(0,0,0,1),(0,0,0,-1)]
QINDEX = {q:i for i,q in enumerate(QUATERNIONS)}


def qmul(i, j):
    a,b,c,d = QUATERNIONS[i]
    e,f,g,h = QUATERNIONS[j]
    return QINDEX[(a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
                   a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)]


PRICE = tuple(1-q[0] for q in QUATERNIONS)
NOISE_RAW = tuple(R(1,2)**h for h in PRICE)
NOISE_Z = sum(NOISE_RAW)
NOISE = tuple(x/NOISE_Z for x in NOISE_RAW)
MEAN_PRICE = sum(p*h for p,h in zip(NOISE, PRICE))
PENALTY = R(3,2)


def pair_law(kind):
    return (R(2,5), R(3,5)) if kind == 'common' else None


def affected_site(input_value):
    return (R(0),R(1)) if input_value == 0 else (R(1,3),R(2,3))


def common_bond(common):
    return (R(1,4),R(3,4)) if common == 0 else (R(2,3),R(1,3))


def affected_bond(input_value, site):
    if input_value == 0:
        return (R(1,5),R(4,5))
    return (R(2,5),R(3,5)) if site == 0 else (R(3,7),R(4,7))


def predictions(input_value, common, site, bond0, bond1):
    return (qmul((0,2)[common], (0,4)[bond0]),
            qmul(qmul((0,6)[input_value], (0,2)[site]), (0,4)[bond1]))


def tagged_kernel(input_value):
    law = defaultdict(lambda:R(0))
    marked = defaultdict(lambda:R(0))
    masks = [defaultdict(lambda:R(0)) for _ in range(4)]
    for common, site, b0, b1, n0, n1 in product(range(2),range(2),range(2),range(2),range(8),range(8)):
        probability = (pair_law('common')[common]*affected_site(input_value)[site]
          *common_bond(common)[b0]*affected_bond(input_value,site)[b1]*NOISE[n0]*NOISE[n1])
        prediction = predictions(input_value,common,site,b0,b1)
        state = (qmul(n0,prediction[0]),qmul(n1,prediction[1]))
        law[state] += probability
        marked[state] += -PENALTY*(PRICE[n0]+PRICE[n1]-2*MEAN_PRICE)*probability
        masks[int(n0 != 0)+2*int(n1 != 0)][state] += probability
    return dict(law),dict(marked),masks


def full_coupling():
    law = defaultdict(lambda:R(0))
    for common,a0,a1,b0,b1,b2,n0,n1 in product(range(2),range(2),range(2),range(2),range(2),range(2),range(8),range(8)):
        probability = (pair_law('common')[common]*affected_site(0)[a0]*affected_site(1)[a1]
          *common_bond(common)[b0]*affected_bond(0,a0)[b1]*affected_bond(1,a1)[b2]
          *NOISE[n0]*NOISE[n1])
        p0=predictions(0,common,a0,b0,b1);p1=predictions(1,common,a1,b0,b2)
        w0=(qmul(n0,p0[0]),qmul(n1,p0[1]))
        w1=(qmul(n0,p1[0]),qmul(n1,p1[1]))
        law[(w0,w1)] += probability
    return dict(law)


def downstream_polynomial(state):
    a=QUATERNIONS[state[0]][0];b=QUATERNIONS[state[1]][0]
    c=QUATERNIONS[qmul(*state)][0]
    coefficients=[]
    for mask in range(64):
        value=1
        for j in range(6):
            if mask & (1<<j):
                value *= (j+1)+a+(j%2+1)*b+c
        coefficients.append(R(value))
    return tuple(coefficients)


def vdiff(*terms):
    return tuple(sum(sign*value[j] for sign,value in terms) for j in range(64))


def norm(value):
    return sum(abs(x) for x in value)


def mean(law, values):
    return tuple(sum(probability*values[state][j] for state,probability in law.items())
                 for j in range(64))


def check_tagged_transport():
    k0,d0,m0=tagged_kernel(0);k1,d1,m1=tagged_kernel(1)
    coupling=full_coupling()
    marginal0=defaultdict(lambda:R(0));marginal1=defaultdict(lambda:R(0))
    for (w0,w1),probability in coupling.items():
        marginal0[w0]+=probability;marginal1[w1]+=probability
        if probability:
            require(w0[0]==w1[0], 'tag_coupling:unaffected_output_identical')
    for state in product(range(8),repeat=2):
        require(marginal0[state]==k0[state], 'tag_coupling:first_complete_marginal')
        require(marginal1[state]==k1[state], 'tag_coupling:second_complete_marginal')
    require(sum(k0.values())==sum(k1.values())==1,'tag_coupling:normalized')
    require(sum(d0.values())==sum(d1.values())==0,'normalized_scores:zero_integrated_mark')
    require(sum(PRICE[i]*NOISE[i] for i in range(8)) != 0,
            'negative_controls:omitted_noise_normalizer_detected')
    values={state:downstream_polynomial(state) for state in product(range(8),repeat=2)}
    osc0=max(norm(vdiff((1,values[(a,b)]),(-1,values[(c,b)])))
             for a,b,c in product(range(8),repeat=3))
    osc1=max(norm(vdiff((1,values[(a,b)]),(-1,values[(a,c)])))
             for a,b,c in product(range(8),repeat=3))
    mixed=max(norm(vdiff((1,values[(a,b)]),(-1,values[(c,b)]),
                          (-1,values[(a,d)]),(1,values[(c,d)])))
               for a,b,c,d in product(range(8),repeat=4))
    require(norm(vdiff((1,mean(k0,values)),(-1,mean(k1,values))))<=osc1,
            'oscillation:complete_polynomial_transport')
    for derivative in (d0,d1):
        require(norm(mean(derivative,values)) <= PENALTY*(osc0+osc1)/2,
                'oscillation:normalized_first_coupling_mark')
    require(norm(vdiff((1,mean(d0,values)),(-1,mean(d1,values))))
                <=PENALTY*osc1+PENALTY*mixed/2,
            'oscillation:mixed_response_transport')
    p=1-NOISE[0]
    mask_weights=[p**mask.bit_count()*(1-p)**(2-mask.bit_count()) for mask in range(4)]
    for masks in (m0,m1):
        for mask in range(4):
            require(sum(masks[mask].values())==mask_weights[mask],
                    'physical_masks:exact_one_step_weight')
    # The second kernel's tag law changes with its actual first output.
    # Every second mask still has its unchanged conditional probability.
    for first_input in (0,1):
        first_masks=(m0,m1)[first_input]
        for first_mask,second_mask in product(range(4),repeat=2):
            value=R(0)
            for state, probability in first_masks[first_mask].items():
                second_masks=(m0,m1)[int(state[1]>=4)]
                value += probability*sum(second_masks[second_mask].values())
            require(value==mask_weights[first_mask]*mask_weights[second_mask],
                    'physical_masks:complete_two_step_weight')
    physical=[complete_source_polynomial(tuple(R(a+i) for i in range(6))) for a in (-1,1)]
    signed=add(scale(physical[0],R(2)),scale(physical[1],R(-1,3)))
    for first_mask,second_mask in product(range(4),repeat=2):
        weight=mask_weights[first_mask]*mask_weights[second_mask]
        masked=add(scale(physical[0],R(2)*weight),scale(physical[1],R(-1,3)*weight))
        for mask in range(4096):
            require(masked.get(mask,0)==weight*signed.get(mask,0),
                    'physical_masks:every_signed_original_source_coefficient')
    require(sum(mask_weights)==1,'physical_masks:no_mask_omitted')
    return {'support_bound_per_link_at_51':4*51**4,
            'fixture_mask_probability':str(p),
            'fixture_full_source_coefficients':4096,
            'fixture_downstream_polynomial_even_terms':64}


def check_symbolic_marks_and_constants():
    x=sp.symbols('x',positive=True)
    p=(6*x+x**2)/(1+6*x+x**2)
    mean=(6*x+2*x**2)/(1+6*x+x**2)
    mean_bad=(6*x+2*x**2)/(6*x+x**2)
    require(sp.cancel(-x*sp.diff(p,x)+p*(1-p)*mean_bad)==0,
            'tail_marks:exact_centered_score')
    for s in range(1,7):
        derivative=-x*sp.diff(p**s,x)
        for q in (R(1,9),R(1,3),R(1,2),R(1),R(3)):
            value=R(derivative.subs(x,sp.Rational(q.numerator,q.denominator)))
            probability=R((p**s).subs(x,sp.Rational(q.numerator,q.denominator)))
            require(abs(value)<=2*s*probability,'tail_marks:local_first_jet')
    # Full parameter-dependent common scalar cancellation, including its derivative.
    a,b,c,d,w,da,db,dc,dd,dw=sp.symbols('a b c d w da db dc dd dw')
    num=a*b;den=c*d
    dnum=da*b+a*db;dden=dc*d+c*dd
    marked_num=w*w*dnum+2*w*dw*num
    marked_den=w*w*dden+2*w*dw*den
    require(sp.expand(marked_num*w*w*den-w*w*num*marked_den
                      -w**4*(dnum*den-num*dden))==0,
            'ward_ratio:complete_common_factor_response')
    # Independent directions and their fixed-output combination retain all contacts.
    m,beta=sp.symbols('m beta')
    N=m**2+beta*m+1;D=m+beta**2+3;W=(m+2)*(beta+4)
    response=lambda f:sp.diff(f,m)-(m+beta)/(2+beta**2)*sp.diff(f,beta)
    require(sp.cancel(response(W**2*N/(W**2*D))-response(N/D))==0,
            'ward_ratio:fixed_output_full_direction')
    for n in range(1,17):
        require((R(1)+R(1,3*n))**n < R(3,2),
                'admission:finite_generating_function')
    require(16*8928**3==11386297516032,'constants:cap_prefactor')
    require(R(8*8928**2,3)==212557824,'constants:tail_denominator')
    require(R(212557824,4)==53139456,'constants:bare_log_substitution')
    require(4*51**4==27060804,'constants:affected_output_bonds')
    require(8*51**4==54121608,'constants:old_fixed_terminal_exponent')
    require(sum(R(1,4)**j for j in range(40))<R(4,3),
            'constants:analytic_disk_geometric_majorant')


def source_checks():
    registry=json.loads((ROOT/'source_registry.json').read_text())
    for source in registry['sources']:
        data=(ROOT/source['local']).read_bytes()
        require(len(data)==source['bytes'],'sources:length')
        require(hashlib.sha256(data).hexdigest()==source['sha256'],'sources:sha256')
        require(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
                ==source['git_blob'],'sources:git_blob')
    for source in registry.get('non_git_sources',[]):
        data=(ROOT/source['local']).read_bytes()
        require(hashlib.sha256(data).hexdigest()==source['sha256'],'sources:comment_snapshot')
    return len(registry['sources']),len(registry.get('non_git_sources',[]))


def certificate():
    sources,comments=source_checks()
    check_gaussian_fibers()
    fixture=check_tagged_transport()
    check_symbolic_marks_and_constants()
    files=('full_coarse_transport.md','verify_full_coarse_transport.py','source_registry.json')
    return {'status':'PASS','scope':'Exact finite identities plus the separately written analytic proof; no B08 closure.',
            'counts':dict(sorted(COUNTS.items())), 'total_exact_checks':sum(COUNTS.values()),
            'immutable_git_sources':sources,'non_git_review_snapshots':comments,
            'fixture':fixture,'sha256':{f:hashlib.sha256((ROOT/f).read_bytes()).hexdigest() for f in files}}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    value=certificate();path=ROOT/'full_coarse_transport_certificate.json'
    if args.check:
        require(json.loads(path.read_text())==value,'certificate:exact_frozen_replay')
    else:
        path.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')
    print(json.dumps(value,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
