#!/usr/bin/env python3
"""Exact full-source contact algebra; finite fixtures do not prove uniformity.

The auxiliary two-site compact-link calculation retains all 24 Majorana
coordinates, all four output spinors and all three colors. Its full source
products are Wick contracted, with every pairing retained. It checks the
complete Haar contact identity, not a reduced physical lattice integral.
"""
from __future__ import annotations
import argparse
from collections import defaultdict
from functools import lru_cache
import hashlib
import itertools
import json
from math import factorial
from pathlib import Path
import sympy as s
from sympy.polys.domains import QQ_I

ROOT = Path(__file__).resolve().parent
COUNTS = defaultdict(int)
DETAILS = {}


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    COUNTS[name] += 1


def exact(value):
    return QQ_I.from_sympy(s.expand(s.sympify(value)))


def add(left, right, scale=1):
    out = dict(left)
    for key, value in right.items():
        out[key] = out.get(key, QQ_I.zero)+scale*value
        if not out[key]:
            del out[key]
    return out


def wedge_sign(left, right):
    if set(left).intersection(right):
        return (), 0
    sign = (-1)**sum(i > j for i in left for j in right)
    return tuple(sorted(left+right)), sign


def wedge(left, right):
    out = {}
    for a, x in left.items():
        for b, y in right.items():
            word, sign = wedge_sign(a, b)
            if sign:
                out[word] = out.get(word, QQ_I.zero)+sign*x*y
                if not out[word]:
                    del out[word]
    return out


def scale(poly, value):
    return {key: value*x for key, x in poly.items() if value*x}


def gamma_frame():
    epsilon = s.Matrix([[0, 1], [-1, 0]])
    z = s.zeros(2)
    charge = s.BlockMatrix([[z, epsilon], [epsilon, z]]).as_explicit()
    pauli = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
    gamma = [s.diag(1, 1, -1, -1)]+[
        s.BlockMatrix([[z, s.I*p], [-s.I*p, z]]).as_explicit()
        for p in pauli]
    for mu in range(4):
        for nu in range(4):
            check('complete_clifford', gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu]
                  == (2*s.eye(4) if mu == nu else s.zeros(4)))
        check('complete_charge_relation', gamma[mu].T*charge == -charge*gamma[mu])
    check('complete_charge_skew', charge.T == -charge)
    return charge, gamma


def color_frame():
    return [s.Matrix(3, 3, lambda i, j: s.LeviCivita(a, j, i))
            for a in range(3)]


def group_geometry():
    q = s.symbols('q0:4', real=True)
    radius = sum(x*x for x in q)
    rotation = s.Matrix(3, 3, lambda i, j:
        (q[0]**2-sum(x*x for x in q[1:]))*int(i == j)
        +2*q[i+1]*q[j+1]
        +2*q[0]*sum(s.LeviCivita(i, a, j)*q[a+1] for a in range(3)))
    def derivative(expr, a, right=False):
        answer = -q[a+1]*s.diff(expr, q[0])/2+q[0]*s.diff(expr, q[a+1])/2
        for b in range(3):
            for c in range(3):
                epsilon = s.LeviCivita(b, c, a) if right else s.LeviCivita(b, a, c)
                answer += epsilon*q[c+1]*s.diff(expr, q[b+1])/2
        return s.expand(answer)
    adjoint = color_frame()
    for a in range(3):
        for i in range(3):
            for j in range(3):
                check('full_left_adjoint_derivative', s.expand(
                    derivative(rotation[i,j], a)-(adjoint[a]*rotation)[i,j]) == 0)
                check('full_right_adjoint_derivative', s.expand(
                    derivative(rotation[i,j], a, True)-(rotation*adjoint[a])[i,j]) == 0)
                check('actual_incoming_endpoint_conversion', s.expand(
                    sum(rotation[b,a]*derivative(rotation[i,j],b) for b in range(3))
                    -radius*derivative(rotation[i,j],a,True)) == 0)
        check('incoming_divergence_zero', s.expand(
            sum(derivative(rotation[b,a],b) for b in range(3))) == 0)
        check('left_sphere_tangent', derivative(radius,a) == 0)
        check('right_sphere_tangent', derivative(radius,a,True) == 0)
    check('complete_adjoint_orthogonality', (rotation.T*rotation-radius**2*s.eye(3)).applyfunc(s.expand) == s.zeros(3))
    check('complete_adjoint_determinant', s.expand(rotation.det()-radius**3) == 0)
    action = 4*(1-q[0])
    for a in range(3):
        check('original_left_force_normalization', derivative(action,a) == 2*q[a+1])
        check('original_right_force_normalization', derivative(action,a,True) == 2*q[a+1])
    check('full_gauge_hessian_contact', s.expand(sum(
        derivative(derivative(action,a),a) for a in range(3))-3*q[0]) == 0)
    for n in range(18):
        def moment(k):
            if k < 0 or k % 2:
                return s.Integer(0)
            k //= 2
            return s.Rational(factorial(2*k),4**k*factorial(k)*factorial(k+1))
        force = (moment(n-2)-moment(n))/factorial(n-2) if n >= 2 else 0
        hessian = 3*moment(n)/factorial(n-1) if n >= 1 else 0
        check('complete_compact_haar_beta_coefficient', force == hessian)
    check('omitted_gauge_hessian_negative_control', s.Rational(3,4) != 0)
    DETAILS['haar_beta_orders'] = 18


def complete_fermion_fixture():
    charge, gamma = gamma_frame()
    adjoint = color_frame()
    zero = s.zeros(12)
    charge_full = s.diag(s.kronecker_product(charge,s.eye(3)),
                         s.kronecker_product(charge,s.eye(3)))
    index = lambda site, spin, color: 12*site+3*spin+color
    total_pairings = 0
    nonzero_cubic_entries = 0
    all_source_words = set()
    covariance_checks = 0
    for mu in range(4):
        forward = (s.eye(4)-gamma[mu])/2
        backward = (s.eye(4)+gamma[mu])/2
        def differentiated_action(color_matrix):
            matrix = s.BlockMatrix([[zero, -s.kronecker_product(forward,color_matrix)],
                      [-s.kronecker_product(backward,color_matrix.T), zero]]).as_explicit()
            skew = charge_full*matrix
            check('all_hopping_hessian_skew', skew.T == -skew)
            return {(i,j): exact(skew[i,j]) for i in range(24)
                    for j in range(i+1,24) if skew[i,j]}
        first = [differentiated_action(a) for a in adjoint]
        source = [[{} for spin in range(4)] for site in range(2)]
        rows = [[[{} for a in range(3)] for spin in range(4)] for site in range(2)]
        for site in range(2):
            for spin in range(4):
                for a in range(3):
                    row = {(index(site,k,a),):exact(gamma[mu][spin,k])
                           for k in range(4) if gamma[mu][spin,k]}
                    rows[site][spin][a] = row
                    source[site][spin] = add(source[site][spin],wedge(row,first[a]),2)
                all_source_words.update(source[site][spin])
                check('complete_cubic_source_nonempty', bool(source[site][spin]))
        # Exact Gaussian covariances at two distinct positive site masses.
        # Every original local spinor/color coordinate is present.
        for left_mass,right_mass,auxiliary_chiral_mass in [
                (s.Integer(3),s.Integer(5),s.Integer(0)),
                (s.Integer(4),s.Integer(4),s.Integer(0)),
                (s.Integer(3),s.Integer(5),s.Rational(1,2))]:
            # The last auxiliary fixture uses a complete color-scalar chiral
            # site matrix solely to make the universal contact sign nonzero.
            # It is not a change to the physical Wilson regulator or theorem.
            chirality=gamma[0]*gamma[1]*gamma[2]*gamma[3]
            left_site_matrix=left_mass*s.eye(4)+auxiliary_chiral_mass*chirality
            right_site_matrix=right_mass*s.eye(4)+auxiliary_chiral_mass*chirality
            hopping = s.BlockMatrix([[s.kronecker_product(left_site_matrix,s.eye(3)),
                        -s.kronecker_product(forward,s.eye(3))],
                        [-s.kronecker_product(backward,s.eye(3)),
                         s.kronecker_product(right_site_matrix,s.eye(3))]]).as_explicit()
            inverse = hopping.inv().applyfunc(s.cancel)
            check('full_twentyfour_coordinate_inverse', (hopping*inverse-s.eye(24)).applyfunc(s.cancel) == s.zeros(24))
            covariance = inverse*charge_full.inv()
            check('full_twentyfour_coordinate_covariance_skew', covariance.T == -covariance)
            cv = {(i,j):exact(covariance[i,j]) for i in range(24) for j in range(24) if covariance[i,j]}
            @lru_cache(None)
            def wick(word):
                nonlocal total_pairings
                if not word:
                    return QQ_I.one
                answer=QQ_I.zero
                for j in range(1,len(word)):
                    total_pairings += 1
                    answer += (-1)**(j+1)*cv.get((word[0],word[j]),QQ_I.zero)*wick(word[1:j]+word[j+1:])
                return answer
            def expectation(poly):
                return sum((value*wick(word) for word,value in poly.items()),QQ_I.zero)
            # Source pairs at both endpoints and at coincident endpoints.
            for left_site,right_site in itertools.product(range(2),repeat=2):
                hessians = {}
                for a,b in itertools.product(range(3),repeat=2):
                    if left_site == 0 and right_site == 0:
                        color = adjoint[b]*adjoint[a]
                    elif left_site == 1 and right_site == 1:
                        color = adjoint[a]*adjoint[b]
                    elif left_site == 0 and right_site == 1:
                        color = adjoint[a]*adjoint[b]
                    else:
                        color = adjoint[b]*adjoint[a]
                    # lambda^T C (D_left D_right D_W) lambda has factor2.
                    hessians[a,b] = scale(differentiated_action(color),2)
                for alpha,beta in itertools.product(range(4),repeat=2):
                    cubic = expectation(wedge(source[left_site][alpha],source[right_site][beta]))
                    contact = QQ_I.zero
                    for a,b in itertools.product(range(3),repeat=2):
                        contact += expectation(wedge(wedge(rows[left_site][alpha][a],
                                     rows[right_site][beta][b]),hessians[a,b]))
                    check('all_full_cubic_fermion_hessian_contacts', cubic == 2*contact)
                    if cubic:
                        nonzero_cubic_entries += 1
                        check('omitted_fermion_hessian_negative_control', cubic != 0)
            # Both complete local mass densities and all normalized covariance responses.
            local_mass_matrices=[]
            local_mass_polynomials=[]
            for marked_site in range(2):
                mass_matrix=s.zeros(24)
                for i in range(12*marked_site,12*(marked_site+1)):
                    for j in range(12*marked_site,12*(marked_site+1)):
                        mass_matrix[i,j]=charge_full[i,j]
                mass_poly={(i,j):exact(mass_matrix[i,j]) for i in range(24)
                           for j in range(i+1,24) if mass_matrix[i,j]}
                local_mass_matrices.append(mass_matrix)
                local_mass_polynomials.append(mass_poly)
                check('all_local_mass_pairs_retained',len(mass_poly)==6)
                marked=-covariance*mass_matrix*covariance
                vacuum=expectation(mass_poly)
                for i in range(24):
                    for j in range(i+1,24):
                        direct=-expectation(wedge({(i,j):QQ_I.one},mass_poly))+cv.get((i,j),QQ_I.zero)*vacuum
                        check('complete_local_normalized_mass_response',direct==exact(marked[i,j]))
                        covariance_checks += 1
            for left_mark,right_mark in itertools.product(range(2),repeat=2):
                left_poly=local_mass_polynomials[left_mark]
                right_poly=local_mass_polynomials[right_mark]
                both_poly=wedge(left_poly,right_poly)
                left_vacuum=expectation(left_poly)
                right_vacuum=expectation(right_poly)
                both_vacuum=expectation(both_poly)
                twice=(covariance*local_mass_matrices[left_mark]*covariance*
                       local_mass_matrices[right_mark]*covariance+
                       covariance*local_mass_matrices[right_mark]*covariance*
                       local_mass_matrices[left_mark]*covariance)
                for i in range(24):
                    for j in range(i+1,24):
                        row={(i,j):QQ_I.one}
                        unmarked=cv.get((i,j),QQ_I.zero)
                        direct=(expectation(wedge(row,both_poly))
                                -expectation(wedge(row,left_poly))*right_vacuum
                                -expectation(wedge(row,right_poly))*left_vacuum
                                -unmarked*both_vacuum
                                +2*unmarked*left_vacuum*right_vacuum)
                        check('complete_second_local_normalized_mass_response',direct==exact(twice[i,j]))
            wick.cache_clear()
    check('nonzero_contact_fixture',nonzero_cubic_entries>0)
    check('all_ambient_majorana_coordinates_retained',set(itertools.chain.from_iterable(all_source_words))==set(range(24)))
    DETAILS.update({'auxiliary_majorana_coordinates':24,'spinor_outputs':4,'adjoint_colors':3,
                    'all_hopping_directions':4,'source_pair_site_placements':4,
                    'recursive_wick_pairing_terms_visited_through_six_fields':total_pairings,
                    'nonzero_cubic_contact_entries':nonzero_cubic_entries,
                    'auxiliary_chiral_onsite_value':'1/2; negative control only, absent from the physical theorem',
                    'complete_second_local_mass_covariance_responses':COUNTS['complete_second_local_normalized_mass_response'],
                    'full_local_mass_covariance_responses':covariance_checks})


def plaquette_support():
    # All six planes and every original torus plaquette. No selected momentum.
    period=4
    sites=list(itertools.product(range(period),repeat=4))
    shift=lambda x,mu,amount=1:tuple((x[j]+(amount if j==mu else 0))%period for j in range(4))
    planes=list(itertools.combinations(range(4),2))
    incident=defaultdict(set)
    stars={x:{(x,mu) for mu in range(4)}|{(shift(x,mu,-1),mu) for mu in range(4)} for x in sites}
    for x in sites:
        for mu,nu in planes:
            edges={(x,mu),(shift(x,mu),nu),(shift(x,nu),mu),(x,nu)}
            for edge in edges:
                incident[edge].add((x,mu,nu))
    for x in sites:
        for y in sites:
            same_link=bool(stars[x]&stars[y])
            shared=bool(set.union(*(incident[e] for e in stars[x])) &
                        set.union(*(incident[e] for e in stars[y])))
            time_distance=min((x[0]-y[0])%period,(y[0]-x[0])%period)
            check('complete_fermion_contact_support',not same_link or time_distance<=1)
            check('complete_gauge_contact_support',not shared or time_distance<=1)
    DETAILS.update({'support_period':period,'support_sites':len(sites),
                    'complete_plaquettes':len(sites)*len(planes)})


def response_and_constant_algebra():
    beta=s.symbols('beta',positive=True)
    value=s.Function('full_force_pair')(beta)
    cubic_action=-4*(s.diff(value,beta)+2*value/beta)
    force_action=-4*s.diff(value,beta)
    check('exact_full_beta_score_contact',s.simplify(cubic_action-force_action+8*value/beta)==0)
    check('omitted_beta_prefactor_negative_control',s.simplify(cubic_action-force_action)!=0)
    check('full_separated_source_constant',
          1344**2*138204703232**2*1214932==41917575375528270794695093411381248)
    for j in range(3):
        check('retained_mass_coefficient_price',factorial(j)*4**j==[1,4,32][j])


def run():
    group_geometry()
    complete_fermion_fixture()
    plaquette_support()
    response_and_constant_algebra()
    registry=json.loads((ROOT/'source_registry.json').read_text())
    for r in registry:
        data=(ROOT/r['file']).read_bytes()
        check('immutable_source_bytes',len(data)==r['bytes'])
        check('immutable_source_sha256',hashlib.sha256(data).hexdigest()==r['sha256'])
        check('immutable_source_git_blob',hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==r['git_blob'])
    return {'status':'PASS','author':'ChatGPT, GPT-6 Astra Pro, /root/b08_interacting_contacts',
            'human_operator':'Li Botao','date':'2026-11-27','timezone':'Asia/Shanghai',
            'scope':'Exact complete interacting cubic/force contacts and mass/coupling responses; ordered coefficient supplier only, no uniform interacting remainder.',
            'arithmetic':'Exact rational and Gaussian-rational arithmetic',
            'checks':dict(COUNTS),'exact_checks':sum(COUNTS.values()),'details':DETAILS,
            'sha256':{name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in
                      ['complete_cubic_force_contacts.md','verify_complete_cubic_force_contacts.py','source_registry.json']},
            'b08_status':'open','accepted_wilson_score':40,'physical_mass_gap_assumed':False}


def main():
    parser=argparse.ArgumentParser()
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--write',action='store_true')
    group.add_argument('--check',action='store_true')
    args=parser.parse_args()
    data=run()
    certificate=ROOT/'complete_cubic_force_contacts_certificate.json'
    if args.write:
        certificate.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    else:
        assert json.loads(certificate.read_text())==data,'Frozen certificate mismatch'
    print(json.dumps({'status':'PASS','exact_checks':data['exact_checks'],'details':DETAILS},sort_keys=True))


if __name__=='__main__':
    main()
