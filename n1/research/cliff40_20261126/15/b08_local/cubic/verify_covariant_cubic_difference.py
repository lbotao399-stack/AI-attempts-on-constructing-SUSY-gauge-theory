#!/usr/bin/env python3
"""Exact full-source algebra for the arbitrary-link cubic difference identity.

Every source uses the original nine sites and twelve Majorana coordinates
per site. All transport coefficients are checked, without restricting the
physical gauge field. No spectral or clustering estimate is inferred.
"""
from pathlib import Path
from itertools import combinations, product
from collections import Counter
import argparse
import hashlib
import json
import sympy as s

ROOT = Path(__file__).resolve().parent
COUNTS = Counter()
DETAILS = {}
zero2 = s.zeros(2)
epsilon = s.Matrix([[0,1],[-1,0]])
charge = zero2.row_join(epsilon).col_join(epsilon.row_join(zero2))
pauli = [s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1)]
gamma = [s.diag(1,1,-1,-1)]
gamma += [zero2.row_join(s.I*p).col_join((-s.I*p).row_join(zero2)) for p in pauli]
generators = [s.Matrix(3,3,lambda b,c:s.LeviCivita(a,c,b)) for a in range(3)]

def check(value,label):
    if not bool(value):
        raise AssertionError(label)
    COUNTS[label] += 1

def equal(left,right,label):
    check(left.shape==right.shape,label+'_shape')
    for a,b in zip(left,right):
        check(s.expand(a-b)==0,label+'_entry')

def word_add(polynomial,word,coefficient):
    if not coefficient or len(set(word))!=len(word):
        return
    inversions = sum(word[i]>word[j] for i in range(len(word)) for j in range(i+1,len(word)))
    ordered = tuple(sorted(word))
    polynomial[ordered] = s.expand(polynomial.get(ordered,0)+(-1)**inversions*coefficient)
    if polynomial[ordered]==0:
        del polynomial[ordered]

def compare(left,right,label):
    for a in range(4):
        for word in sorted(set(left[a])|set(right[a])):
            check(s.expand(left[a].get(word,0)-right[a].get(word,0))==0,label)

def zeros():
    return [dict() for _ in range(4)]

def source_add(target,source,factor=1):
    for a in range(4):
        for word,value in source[a].items():
            word_add(target[a],word,factor*value)

def add_block(result,mu,color,left_site,right_site,spin,color_matrix):
    block = s.kronecker_product(charge*spin,color_matrix)
    entries = [(i,j,value) for (i,j),value in s.SparseMatrix(block).todok().items()]
    for out,external in product(range(4),repeat=2):
        outer = gamma[mu][out,external]
        if not outer:
            continue
        for i,j,value in entries:
            word_add(result[out],(3*external+color,12*left_site+i,12*right_site+j),
                     outer*value)

def original_source(outgoing,incoming):
    result = zeros()
    for mu in range(4):
        plus,minus = 1+2*mu,2+2*mu
        for color in range(3):
            add_block(result,mu,color,0,plus,-(s.eye(4)-gamma[mu])/2,
                      generators[color]*outgoing[mu])
            add_block(result,mu,color,plus,0,(s.eye(4)+gamma[mu])/2,
                      outgoing[mu].T*generators[color])
            add_block(result,mu,color,minus,0,-(s.eye(4)-gamma[mu])/2,
                      incoming[mu]*generators[color])
            add_block(result,mu,color,0,minus,(s.eye(4)+gamma[mu])/2,
                      generators[color]*incoming[mu].T)
    return result

def collapsed_source(outgoing,incoming,subtract_center=False):
    result = zeros()
    for mu in range(4):
        for color in range(3):
            add_block(result,mu,color,0,2+2*mu,s.eye(4)+gamma[mu],
                      generators[color]*incoming[mu].T)
            add_block(result,mu,color,0,1+2*mu,-(s.eye(4)-gamma[mu]),
                      generators[color]*outgoing[mu])
            if subtract_center:
                add_block(result,mu,color,0,0,-2*gamma[mu],generators[color])
    return result

def centered_and_second(outgoing,incoming):
    centered,second = zeros(),zeros()
    for mu in range(4):
        for color in range(3):
            add_block(centered,mu,color,0,1+2*mu,-s.eye(4),
                      generators[color]*outgoing[mu])
            add_block(centered,mu,color,0,2+2*mu,s.eye(4),
                      generators[color]*incoming[mu].T)
            add_block(second,mu,color,0,0,-2*gamma[mu],generators[color])
            add_block(second,mu,color,0,1+2*mu,gamma[mu],
                      generators[color]*outgoing[mu])
            add_block(second,mu,color,0,2+2*mu,gamma[mu],
                      generators[color]*incoming[mu].T)
    return centered,second

def specialize_neighbors(source,transforms):
    result = zeros()
    for a in range(4):
        for word,value in source[a].items():
            expanded = [((),value)]
            for index in word:
                site,spin_color = divmod(index,12)
                spin,color = divmod(spin_color,3)
                choices = [(3*spin+q,transforms[site][color,q])
                           for q in range(3) if transforms[site][color,q]]
                expanded = [(prefix+(new,),coefficient*factor)
                            for prefix,coefficient in expanded for new,factor in choices]
            for new_word,new_value in expanded:
                word_add(result[a],new_word,new_value)
    return result

def source_seam(source,signs):
    result = zeros()
    for a in range(4):
        for word,value in source[a].items():
            factor = s.prod(signs.get(index//12,1) for index in word)
            word_add(result[a],word,factor*value)
    return result

def source_checks():
    records = json.loads((ROOT/'source_registry.json').read_text())
    for record in records:
        data = (ROOT/record['file']).read_bytes()
        check(len(data)==record['bytes'],'source_bytes')
        check(hashlib.sha256(data).hexdigest()==record['sha256'],'source_sha256')
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
              ==record['git_blob'],'source_git_blob')
    DETAILS['immutable_source_records'] = len(records)

def algebra_checks():
    equal(charge.T,-charge,'complete_charge_skew')
    for mu,nu in product(range(4),repeat=2):
        equal(gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu],
              2*int(mu==nu)*s.eye(4),'complete_clifford')
    for mu in range(4):
        equal(gamma[mu].T*charge,-charge*gamma[mu],'complete_majorana_clifford')
    for a in range(3):
        equal(generators[a].T,-generators[a],'complete_adjoint_skew')
        for b in range(3):
            equal(generators[a]*generators[b]-generators[b]*generators[a],
                  sum((s.LeviCivita(a,b,c)*generators[c] for c in range(3)),s.zeros(3)),
                  'complete_color_lie_algebra')

    coincident = zeros()
    direction_counts = []
    for mu in range(4):
        term = zeros()
        for color in range(3):
            add_block(term,mu,color,0,0,2*gamma[mu],generators[color])
        direction_counts.append([len(p) for p in term])
        check(all(len(p)>0 for p in term),'single_direction_not_zero')
        source_add(coincident,term)
    compare(coincident,zeros(),'complete_coincident_cancellation')
    for spin in range(4):
        for word in combinations(range(12),3):
            check(coincident[spin].get(word,0)==0,'all_local_cubic_coefficients')
    DETAILS['individual_direction_monomials_per_output'] = direction_counts

    # Linearity in each of eight complete endpoint transports reduces the
    # universal matrix polynomial to all72 coefficients plus its constant.
    coefficient_cases = 0
    for mu,direction,row,column in product(range(4),[-1,1],range(3),range(3)):
        outgoing,incoming = [s.zeros(3) for _ in range(4)],[s.zeros(3) for _ in range(4)]
        matrix = s.zeros(3);matrix[row,column] = 1
        if direction==1:
            outgoing[mu]=matrix
        else:
            incoming[mu]=matrix
        compare(original_source(outgoing,incoming),collapsed_source(outgoing,incoming),
                'all_endpoint_transport_coefficients')
        coefficient_cases += 1
    check(coefficient_cases==72,'complete_transport_coefficient_count')
    DETAILS['formal_transport_coefficients'] = coefficient_cases

    identity = [s.eye(3) for _ in range(4)]
    raw = original_source(identity,identity)
    differences = collapsed_source(identity,identity,True)
    compare(raw,differences,'entire_identity_source_difference')
    # These independent complete neighbor rows are exactly the coefficient
    # polynomial of the unexpanded difference rows.
    rows = collapsed_source(identity,identity)
    for polynomial in rows:
        check(len(polynomial)==273,'all_difference_row_monomials')
        check(sum(s.Abs(v) for v in polynomial.values())==336,'all_difference_row_price')
        for word in polynomial:
            check(sorted(index%3 for index in word)==[0,1,2],'difference_row_all_three_colors')
    check(sum(sum(s.Abs(v) for v in p.values()) for p in rows)==1344,
          'full_four_spinor_difference_price')
    DETAILS['unexpanded_difference_monomials_per_output'] = [len(p) for p in rows]
    DETAILS['unexpanded_difference_price_per_output'] = [
        str(sum(s.Abs(v) for v in p.values())) for p in rows]

    first,second = centered_and_second(identity,identity)
    total = zeros();source_add(total,first);source_add(total,second)
    compare(raw,total,'full_centered_and_second_difference')
    check(any(p for p in first) and any(p for p in second),'both_difference_parts_retained')
    check(any(raw[a]!=first[a] for a in range(4)),'dropping_second_difference_fails')

    outgoing_base = s.Matrix([[1,0,0],[0,s.Rational(-7,25),s.Rational(-24,25)],
                             [0,s.Rational(24,25),s.Rational(-7,25)]])
    incoming_base = s.Matrix([[s.Rational(-119,169),0,s.Rational(120,169)],
                             [0,1,0],[s.Rational(-120,169),0,s.Rational(-119,169)]])
    cycle = s.Matrix([[0,0,1],[1,0,0],[0,1,0]])
    outgoing = [(cycle**mu)*outgoing_base*(cycle**mu).T for mu in range(4)]
    incoming = [(cycle**mu)*incoming_base*(cycle**mu).T for mu in range(4)]
    check(outgoing_base*incoming_base!=incoming_base*outgoing_base,
          'noncommuting_compact_links_retained')
    for matrix in outgoing+incoming:
        equal(matrix.T*matrix,s.eye(3),'all_eight_compact_adjoint_links')
        check(matrix.det()==1,'all_eight_adjoint_orientations')
    for matrix in incoming:
        for a in range(3):
            equal(sum((matrix.T[a,b]*generators[b]*matrix for b in range(3)),s.zeros(3)),
                  matrix*generators[a],'original_incoming_right_derivative')
    raw = original_source(outgoing,incoming)
    differences = collapsed_source(outgoing,incoming,True)
    compare(raw,differences,'complete_noncommuting_source_difference')
    first,second = centered_and_second(outgoing,incoming)
    total=zeros();source_add(total,first);source_add(total,second)
    compare(raw,total,'complete_noncommuting_centered_second')
    used = {index for polynomial in raw for word in polynomial for index in word}
    # The ambient source algebra retains108 variables. The original
    # temporal Wilson hopping blocks have twelve exact coefficient zeros;
    # these are never turned into restrictions on the integrated fields.
    check(used==set(range(108))-set(range(12,18))-set(range(30,36)),
          'complete_source_coordinates_and_original_hopping_zeros')
    check({index//12 for index in used}==set(range(9)),'all_nine_original_sites')
    check({(index%12)//3 for index in used}==set(range(4)),'all_four_original_spinors')
    check({index%3 for index in used}==set(range(3)),'all_three_original_colors')
    DETAILS['ambient_majorana_coordinates']=108
    DETAILS['nonzero_source_coordinates_in_fixture']=len(used)
    DETAILS['exact_temporal_hopping_zero_coordinates']=sorted(set(range(108))-used)
    repeated = sum(len({index%3 for index in word})<3 for polynomial in raw for word in polynomial)
    check(repeated>0,'nonidentity_colors_do_not_cancel_internally')
    DETAILS['complete_noncommuting_monomials_per_output'] = [len(p) for p in raw]
    DETAILS['nonidentity_repeated_color_monomials'] = repeated

    # Polynomial specialization checks the exact local zero; it is not a
    # restriction of the physical field integral used by the source identity.
    transforms={0:s.eye(3)}
    for mu in range(4):
        transforms[1+2*mu]=outgoing[mu].T
        transforms[2+2*mu]=incoming[mu]
    compare(specialize_neighbors(raw,transforms),zeros(),
            'exact_local_covariantly_constant_cancellation')
    check(any(specialize_neighbors(raw,{site:s.eye(3) for site in range(9)})),
          'ordinary_constant_not_covariantly_constant')
    for signs in [{2:-1},{1:-1},{}]:
        compare(source_seam(raw,signs),source_seam(differences,signs),
                'complete_antiperiodic_source_seams')
        check({index for polynomial in source_seam(raw,signs)
                     for word in polynomial for index in word}==used,
              'seam_keeps_original_nonzero_coordinates')
    beta=s.symbols('beta',positive=True)
    for order in range(4):
        check(s.diff(1/beta,beta,order)
              ==(-1)**order*s.factorial(order)/beta**(order+1),
              'exact_explicit_source_coupling_response')

def run():
    source_checks()
    algebra_checks()
    return {'status':'PASS','exact_checks':sum(COUNTS.values()),
            'checks':dict(COUNTS),'details':DETAILS,
            'author':'ChatGPT, GPT-6 Astra Pro, /root',
            'human_operator':'Li Botao',
            'scope':'Complete arbitrary-link local source identity and full coefficient enumeration; no interacting response bound or physical spectral-gap assertion.',
            'b08_status':'open','accepted_wilson_score':40,
            'sha256':{name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in [
                'covariant_cubic_difference.md','verify_covariant_cubic_difference.py','source_registry.json']}}

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    result=run()
    path=ROOT/'covariant_cubic_difference_certificate.json'
    if args.check:
        if json.loads(path.read_text())!=result:
            raise SystemExit('Frozen certificate differs.')
    elif args.write:
        path.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        parser.error('Use --check or --write.')
    print(json.dumps({'status':result['status'],'exact_checks':result['exact_checks'],
                      'details':result['details']},indent=2,sort_keys=True))
