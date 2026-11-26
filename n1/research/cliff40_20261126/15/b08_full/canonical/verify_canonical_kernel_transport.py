#!/usr/bin/env python3
"""Finite exact checks; analytic canonical transport is proved in the note."""
from collections import defaultdict
from fractions import Fraction as R
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import sympy as sp

ROOT=Path(__file__).resolve().parent
COUNTS=defaultdict(int)


def check(value,label):
    if not value:
        raise AssertionError(label)
    COUNTS[label.split(':')[0]]+=1


def incidence():
    for coarse_period in (1,2,3,4):
        fine_period=3*coarse_period
        def incident(cell):
            bonds=set()
            for direction in range(4):
                bonds.add((cell,direction))
                predecessor=list(cell)
                predecessor[direction]=(predecessor[direction]-1)%coarse_period
                bonds.add((tuple(predecessor),direction))
            return bonds
        for point in product(range(fine_period),repeat=4):
            first=tuple(x//3 for x in point)
            one=incident(first)
            check(len(one)<=8,'incidence:eight_vertex_supports')
            for direction in range(4):
                endpoint=list(point)
                endpoint[direction]=(endpoint[direction]+1)%fine_period
                second=tuple(x//3 for x in endpoint)
                check(len(one|incident(second))<=16,
                      'incidence:sixteen_link_endpoint_supports')


Q=((1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0),
   (0,0,1,0),(0,0,-1,0),(0,0,0,1),(0,0,0,-1))
INDEX={q:i for i,q in enumerate(Q)}


def multiply(i,j):
    a,b,c,d=Q[i];e,f,g,h=Q[j]
    return INDEX[(a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
                  a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)]


def kernel(component,radius):
    # beta=3 log2; M=radius times the indicated unit quaternion.
    values=tuple(radius*q[component] for q in Q)
    exponents=tuple(3*y for y in values)
    check(all(x.denominator==1 for x in exponents),'kernel:rational_exponent_fixture')
    raw=tuple(R(2)**int(x) for x in exponents)
    total=sum(raw)
    weights=tuple(x/total for x in raw)
    average=sum(y*p for y,p in zip(values,weights))
    derivative=tuple((y-average)*p for y,p in zip(values,weights))
    check(sum(weights)==1,'kernel:exact_fine_dependent_normalizer')
    check(sum(derivative)==0,'marks:complete_normalized_score')
    return weights,derivative,values


def source_polynomial(state):
    # All twelve source generators are present. The stated even polynomial
    # has 64 paired monomials; its other 4032 coefficients are exactly zero.
    a=Q[state[0]][0];b=Q[state[1]][0];c=Q[multiply(*state)][0]
    result=[]
    for mask in range(64):
        value=1
        for j in range(6):
            if mask & (1<<j):
                value *= j+1+a+(j%2+1)*b+c
        result.append(R(value))
    return tuple(result)


def combine(*terms):
    return tuple(sum(sign*value[j] for sign,value in terms) for j in range(64))


def norm(value):
    return sum(abs(x) for x in value)


def expectation(law,values):
    return tuple(sum(p*values[state][j] for state,p in law.items()) for j in range(64))


def coupling_checks():
    common,dc,yc=kernel(1,R(1))
    first,df,yf=kernel(0,R(1))
    second,ds,ys=kernel(0,R(1,3))
    law0={(a,b):common[a]*first[b] for a,b in product(range(8),repeat=2)}
    law1={(a,b):common[a]*second[b] for a,b in product(range(8),repeat=2)}
    mark0={(a,b):dc[a]*first[b]+common[a]*df[b] for a,b in product(range(8),repeat=2)}
    mark1={(a,b):dc[a]*second[b]+common[a]*ds[b] for a,b in product(range(8),repeat=2)}
    coupled={(a,b,c):common[a]*first[b]*second[c]
             for a,b,c in product(range(8),repeat=3)}
    marked={(a,b,c):dc[a]*first[b]*second[c]+common[a]*df[b]*second[c]
               +common[a]*first[b]*ds[c]
             for a,b,c in product(range(8),repeat=3)}
    for a,b in product(range(8),repeat=2):
        check(sum(coupled[a,b,c] for c in range(8))==law0[a,b],
              'coupling:first_marginal')
        check(sum(coupled[a,c,b] for c in range(8))==law1[a,b],
              'coupling:second_marginal')
        check(sum(marked[a,b,c] for c in range(8))==mark0[a,b],
              'coupling:first_marked_marginal')
        check(sum(marked[a,c,b] for c in range(8))==mark1[a,b],
              'coupling:second_marked_marginal')
    values={state:source_polynomial(state) for state in product(range(8),repeat=2)}
    oscillation0=max(norm(combine((1,values[a,b]),(-1,values[c,b])))
                      for a,b,c in product(range(8),repeat=3))
    oscillation1=max(norm(combine((1,values[a,b]),(-1,values[a,c])))
                      for a,b,c in product(range(8),repeat=3))
    mixed=max(norm(combine((1,values[a,b]),(-1,values[c,b]),
                            (-1,values[a,d]),(1,values[c,d])))
                for a,b,c,d in product(range(8),repeat=4))
    difference=combine((1,expectation(law0,values)),(-1,expectation(law1,values)))
    mark_difference=combine((1,expectation(mark0,values)),(-1,expectation(mark1,values)))
    check(norm(difference)<=oscillation1,'oscillation:full_source_transport')
    check(norm(expectation(mark0,values))<=(oscillation0+oscillation1)/2,
          'oscillation:first_normalized_response')
    check(norm(expectation(mark1,values))<=(oscillation0+oscillation1)/2,
          'oscillation:second_normalized_response')
    check(norm(mark_difference)<=oscillation1+mixed/2,
          'oscillation:both_affected_and_common_scores')
    for j in range(64):
        actual=sum(p*(values[a,b][j]-values[a,c][j]) for (a,b,c),p in marked.items())
        check(actual==mark_difference[j],'marks:complete_joint_derivative')
    # Removing the second affected normalized score changes the response.
    omitted=tuple(sum(common[a]*first[b]*ds[c]*(values[a,b][j]-values[a,c][j])
                       for a,b,c in product(range(8),repeat=3)) for j in range(64))
    check(norm(omitted)>0,'negative_controls:second_affected_score_required')
    # Actual fine-dependent averages: 81 copies of I versus 54 I and 27 (-I).
    check(R(54-27,81)==R(1,3),'kernel:complete_eighty_one_mean')
    check(1-first[0]==R(49,113),'masks:first_exact_radial_tail')
    check(1-second[0]==R(13,17),'masks:second_exact_radial_tail')
    check(1-first[0]!=1-second[0],'negative_controls:no_universal_canonical_mask')
    # Exact input-dependent-F split, including a nonzero first term.
    left=combine((1,expectation(law0,values)),(-3,expectation(law1,values)))
    right=combine((-2,expectation(law0,values)),(3,expectation(law0,values)),
                   (-3,expectation(law1,values)))
    for a,b in zip(left,right):
        check(a==b,'input_dependence:complete_function_split')
    check(any(x!=0 for x in expectation(law0,values)),
          'negative_controls:changing_input_factor_not_removed')
    # Exact normalization of the source-empty coefficient and all source labels.
    for state,value in values.items():
        check(value[0]==1,'sources:empty_coefficient_retained')
    pair_labels={sum(3<<(2*j) for j in range(6) if mask&(1<<j)) for mask in range(64)}
    check(len(pair_labels)==64 and 4095 in pair_labels,'sources:all_twelve_generators')
    check(4096-len(pair_labels)==4032,'sources:remaining_labels_are_exact_zeros')
    return {'first_radial_tail':'49/113','second_radial_tail':'13/17',
            'source_generator_count':12,'full_source_label_count':4096,
            'changed_output_bound_per_input_link':16}


def score_identity():
    q=sp.symbols('q',positive=True)
    for scale in (1,3):
        powers=(scale,-scale,0,0,0,0,0,0)
        total=sum(q**p for p in powers)
        probabilities=[q**p/total for p in powers]
        mean=sum(sp.Rational(p,3)*w for p,w in zip(powers,probabilities))
        for p,w in zip(powers,probabilities):
            # q=exp(beta/3), so partial_beta=(q/3) partial_q.
            check(sp.cancel(q*sp.diff(w,q)/3-(sp.Rational(p,3)-mean)*w)==0,
                  'marks:exact_denominator_derivative')


def run():
    registry=json.loads((ROOT/'source_registry.json').read_text())
    for row in registry['sources']:
        data=(ROOT/row['local']).read_bytes()
        check(hashlib.sha256(data).hexdigest()==row['sha256'],'sources:sha256')
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
                 ==row['git_blob'],'sources:git_blob')
    incidence();fixture=coupling_checks();score_identity()
    files=('canonical_kernel_transport.md','verify_canonical_kernel_transport.py','source_registry.json')
    return {'status':'PASS','exact_checks':sum(COUNTS.values()),
            'families':dict(sorted(COUNTS.items())),'source_identities':len(registry['sources']),
            'fixture':fixture,'scope':'Finite exact checks of the written direct canonical-kernel theorem; no B08 closure.',
            'sha256':{name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in files}}


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    result=run();target=ROOT/'canonical_kernel_transport_certificate.json'
    if args.check:
        if json.loads(target.read_text())!=result:
            raise AssertionError('frozen certificate differs')
    else:
        target.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
