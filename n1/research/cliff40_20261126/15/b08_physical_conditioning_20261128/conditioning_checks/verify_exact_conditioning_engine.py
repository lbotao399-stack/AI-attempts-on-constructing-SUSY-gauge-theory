#!/usr/bin/env python3
"""Exact rational checks of the proposed finite conditioning certificate engine.

This is a generic certificate-engine verifier. It does not compute the
original N=36 Wilson integral or claim a numerical margin for that model.
Every Taylor polynomial is accompanied by a rigorous remainder.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
import itertools
import json
import math
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
CHECKS = []


def check(name, condition, coverage=None):
    if not condition:
        raise AssertionError(name)
    item = {"name": name, "passed": True}
    if coverage is not None:
        item["coverage"] = coverage
    CHECKS.append(item)


def frac(value):
    return Fraction(int(sp.numer(value)), int(sp.denom(value)))


def clean(poly):
    return {powers: Fraction(value) for powers, value in poly.items() if value}


def constant(value, variables):
    return {} if not value else {(0,)*variables: Fraction(value)}


def variable(index, variables):
    powers = [0]*variables
    powers[index] = 1
    return {tuple(powers): Fraction(1)}


def add(*polynomials):
    answer = {}
    for poly in polynomials:
        for powers, value in poly.items():
            answer[powers] = answer.get(powers, Fraction(0)) + value
    return clean(answer)


def scale(poly, value):
    return clean({powers: coefficient*value for powers, coefficient in poly.items()})


def multiply(left, right):
    answer = {}
    for p, a in left.items():
        for q, b in right.items():
            powers = tuple(x+y for x, y in zip(p, q))
            answer[powers] = answer.get(powers, Fraction(0)) + a*b
    return clean(answer)


def power(poly, exponent, variables):
    answer = constant(1, variables)
    for _ in range(exponent):
        answer = multiply(answer, poly)
    return answer


def evaluate(poly, values):
    return sum((coefficient*math.prod(x**p for x, p in zip(values, powers))
                for powers, coefficient in poly.items()), Fraction(0))


def derivative(poly, index):
    answer = {}
    for powers, coefficient in poly.items():
        if powers[index]:
            lowered = list(powers)
            lowered[index] -= 1
            answer[tuple(lowered)] = coefficient*powers[index]
    return clean(answer)


def coefficient_bound(poly, radii):
    return sum((abs(coefficient)*math.prod(radius**p for radius,p in zip(radii,powers))
                for powers, coefficient in poly.items()), Fraction(0))


def haar_moment(exponents):
    """Normalized Haar on one SU(2) link, identified with the full unit S^3."""
    if len(exponents) != 4:
        raise ValueError("one link has all four quaternion coordinates")
    if any(exponent % 2 for exponent in exponents):
        return Fraction(0)
    halves = [exponent//2 for exponent in exponents]
    numerator = math.prod(Fraction(math.factorial(2*n), 4**n*math.factorial(n))
                          for n in halves)
    return numerator/math.factorial(sum(halves)+1)


def integrate_haar(poly, links, parameters=2):
    answer = {}
    for powers, coefficient in poly.items():
        if len(powers) != parameters+4*links:
            raise ValueError("wrong complete variable count")
        coefficient *= math.prod(haar_moment(powers[parameters+4*j:parameters+4*j+4])
                                  for j in range(links))
        prefix = powers[:parameters]
        answer[prefix] = answer.get(prefix, Fraction(0))+coefficient
    return clean(answer)


def taylor_order(action_bound, requested_tail):
    if action_bound < 0 or requested_tail <= 0:
        raise ValueError("invalid certified Taylor request")
    order = 0
    tail = Fraction(action_bound)
    while tail > requested_tail:
        order += 1
        tail *= action_bound/Fraction(order+1)
    return order, tail


def exp_minus_polynomial(exponent, order, variables):
    answer = constant(1, variables)
    term = constant(1, variables)
    for j in range(1, order+1):
        term = scale(multiply(term, exponent), Fraction(-1,j))
        answer = add(answer, term)
    return answer


def exp_minus_independent_interval(x, order=80):
    """Independent positive-series reciprocal enclosure, using no floats."""
    if x < 0 or order+2 <= x:
        raise ValueError("positive-series tail requires a decreasing ratio")
    total = Fraction(1)
    term = Fraction(1)
    for j in range(1,order+1):
        term *= x/j
        total += term
    next_term = term*x/(order+1)
    tail = next_term/(1-x/Fraction(order+2))
    return 1/(total+tail), 1/total


def raw_wronskian(amplitudes):
    """Six already integrated amplitudes; independent histories are retained."""
    if len(amplitudes) != 6:
        raise ValueError("six original time readouts are required")
    c1, c1plus, c1minus, c2, c2plus, c2minus = amplitudes
    return scale(add(multiply(c1,c1plus), scale(multiply(c1,c1minus),-1),
                     scale(multiply(c2,c2plus),-1), multiply(c2,c2minus)), Fraction(1,2))


def ceiling(value):
    return -((-value.numerator)//value.denominator)


def rectangle_mesh(polynomials, rectangle, tolerance):
    variables = len(rectangle)
    if variables != 2 or max(abs(value) for value in rectangle[0]) > 1:
        raise ValueError("the declared mass/beta mesh uses |m|<=1")
    # Match the theorem's safe mass radius one and its exact same-number
    # subdivision of both axes, including the least admissible grid count.
    radii = [Fraction(1),max(abs(value) for value in rectangle[1])]
    lipschitz = [[coefficient_bound(derivative(poly,j),radii) for j in range(variables)]
                 for poly in polynomials]
    undivided = [sum((bounds[j]*(b-a)/2 for j,(a,b) in enumerate(rectangle)),Fraction(0))
                 for bounds in lipschitz]
    pieces = max(1,ceiling(max(undivided)/tolerance))
    boxes = [pieces]*variables
    variation = max(undivided)/pieces
    if pieces > 1 and max(undivided)/(pieces-1) <= tolerance:
        raise AssertionError("grid count was not the least admissible integer")
    if variation > tolerance:
        raise AssertionError("mesh variation exceeds advertised budget")
    axes = [[a+(b-a)*Fraction(2*i+1,2*boxes[j]) for i in range(boxes[j])]
            for j,(a,b) in enumerate(rectangle)]
    return list(itertools.product(*axes)), lipschitz, boxes, variation


def certificate_stage(integrands, exponent, action_bound, majorant, rectangle, stage, links=1):
    if len(integrands) != 7 or majorant < 1:
        raise ValueError("Z plus all six amplitudes and M>=1 are required")
    tolerance = Fraction(1,2**stage)
    order, tail = taylor_order(action_bound, tolerance/(12*majorant**2))
    if tail > 1:
        raise AssertionError("raw-product bound requires tail<=1")
    variables = 2+4*links
    weight = exp_minus_polynomial(exponent, order, variables)
    integrated = [integrate_haar(multiply(poly,weight), links) for poly in integrands]
    raw = raw_wronskian(integrated[1:])
    centers, lipschitz, boxes, variation = rectangle_mesh([integrated[0],raw], rectangle, tolerance)
    zmin = min(evaluate(integrated[0],center) for center in centers)
    wmin = min(evaluate(raw,center) for center in centers)
    accepted = zmin >= 4*tolerance and wmin >= 4*tolerance
    zerror = majorant*tail
    werror = 6*majorant**2*tail
    if accepted:
        if zmin-variation-zerror < tolerance or wmin-variation-werror < tolerance:
            raise AssertionError("accepted lower-bound budget is invalid")
    return {
        "stage": stage, "Taylor_order": order, "Taylor_tail": str(tail),
        "mesh_boxes": boxes, "mesh_centers": len(centers),
        "derivative_coefficient_bounds": [[str(value) for value in bounds] for bounds in lipschitz],
        "variation_bound": str(variation), "Z_center_min": str(zmin),
        "raw_W_center_min": str(wmin), "accepted": accepted,
        "Z_lower_if_accepted": str(tolerance),
        "normalized_W_lower_if_accepted": str(tolerance/majorant**2),
        "Z_approximation_error": str(zerror), "raw_W_approximation_error": str(werror)
    }


def grassmann_sign(left, right):
    if left & right:
        return 0
    parity = sum((right & ((1 << j)-1)).bit_count()
                 for j in range(left.bit_length()) if (left >> j)&1)
    return -1 if parity%2 else 1


def grassmann_exponential(matrix):
    coordinates = len(matrix)
    answer = {0: Fraction(1)}
    for i in range(coordinates):
        for j in range(i+1, coordinates):
            if not matrix[i][j]:
                continue
            pair = (1 << i)|(1 << j)
            update = dict(answer)
            for mask,value in answer.items():
                sign = grassmann_sign(mask,pair)
                if sign:
                    target = mask|pair
                    update[target] = update.get(target,Fraction(0))+sign*value*matrix[i][j]
            answer = {mask:value for mask,value in update.items() if value}
    return answer


def direct_complete_source_integral(matrix):
    """Original exp(-psi M psi/2 + eta psi), with complete source ordering.

    Variables are eta_0..eta_11 followed by psi_0..psi_11. After the i-th
    source factor, a missing psi_i can no longer be supplied. Terms with
    that missing variable have zero final Berezin integral and are not
    carried in the coefficient extraction. No nonzero source is lost.
    """
    coordinates = len(matrix)
    field_mask = (1 << coordinates)-1
    gaussian = grassmann_exponential([[-entry for entry in row] for row in matrix])
    answer = {}
    for original_mask, original_value in gaussian.items():
        mask = original_mask << coordinates
        value = original_value
        for i in range(coordinates):
            if not ((mask >> (coordinates+i))&1):
                factor = (1 << i)|(1 << (coordinates+i))
                value *= grassmann_sign(mask,factor)
                mask |= factor
        if (mask >> coordinates) != field_mask:
            raise AssertionError("Berezin coefficient incomplete")
        source_mask = mask & field_mask
        answer[source_mask] = answer.get(source_mask,Fraction(0))+value
    return {mask:value for mask,value in answer.items() if value}


def pfaffian_factory(matrix):
    @lru_cache(None)
    def pfaffian(mask):
        if not mask:
            return Fraction(1)
        if mask.bit_count()%2:
            return Fraction(0)
        first_bit = mask & -mask
        first = first_bit.bit_length()-1
        remaining = mask ^ first_bit
        answer = Fraction(0)
        position = 0
        while remaining:
            bit = remaining & -remaining
            j = bit.bit_length()-1
            answer += (-1)**position*matrix[first][j]*pfaffian(mask ^ first_bit ^ bit)
            remaining ^= bit
            position += 1
        return answer
    return pfaffian


def full_majorana_fixtures():
    pauli = [sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.diag(1,-1)]
    nil = sp.zeros(2)
    gamma0 = sp.BlockMatrix([[nil,sp.eye(2)],[sp.eye(2),nil]]).as_explicit()
    gamma2 = sp.BlockMatrix([[nil,sp.I*pauli[1]],[-sp.I*pauli[1],nil]]).as_explicit()
    charge = gamma2*gamma0
    generators = [-sp.I*s/2 for s in pauli]
    def rotation(quaternion):
        unitary = quaternion[0]*sp.eye(2)+sum((sp.I*quaternion[j+1]*pauli[j]
                                             for j in range(3)),sp.zeros(2))
        return sp.Matrix(3,3,lambda i,j:sp.simplify(-2*sp.trace(generators[i]*unitary*generators[j]*unitary.H)))
    spatial = rotation([sp.Rational(3,5),sp.Rational(4,5),0,0])
    temporal = rotation([sp.Rational(12,13),0,sp.Rational(5,13),0])
    if spatial*temporal == temporal*spatial:
        raise AssertionError("full-color fixture accidentally commutes")
    mass = sp.Rational(-1,2592)
    kinetic = (mass+2)*sp.eye(3)+(temporal+temporal.T)/2-(spatial+spatial.T)/2
    wilson = sp.kronecker_product(sp.eye(4),kinetic)
    wilson -= sp.kronecker_product(gamma0,(temporal-temporal.T)/2)
    wilson += sp.kronecker_product(gamma2,(spatial-spatial.T)/2)
    full_charge = sp.kronecker_product(charge,sp.eye(3))
    charge_entries = [[frac(full_charge[i,j]) for j in range(12)] for i in range(12)]
    orientation = pfaffian_factory(charge_entries)((1 << 12)-1)
    if abs(orientation) != 1:
        raise AssertionError("canonical charge orientation")
    first = full_charge*wilson
    singular = sp.zeros(12)
    for j in range(1,6):
        singular[2*j,2*j+1] = j+1
        singular[2*j+1,2*j] = -j-1
    congruence = sp.eye(12)
    for i in range(11):
        congruence[i,i+1] = sp.Rational((i%3)+1,5)
    second = congruence.T*singular*congruence
    total_subsets = 0
    for name, fixture in (("noncommuting_Wilson_form",first),("singular_full_congruence",second)):
        if fixture.T != -fixture or fixture.rows != 12:
            raise AssertionError("not the complete twelve-coordinate skew fixture")
        matrix = [[frac(fixture[i,j]) for j in range(12)] for i in range(12)]
        direct = {mask:value/orientation for mask,value in direct_complete_source_integral(matrix).items()}
        pfaffian = pfaffian_factory(matrix)
        full = (1 << 12)-1
        for source in range(1 << 12):
            degree = source.bit_count()
            # The canonical minus action contributes the complementary
            # half-degree sign as well as the ordered source factor sign.
            expected = (Fraction(0) if degree%2 else
                        (-1)**(degree*(degree-1)//2+(12-degree)//2)
                        *grassmann_sign(source,full ^ source)*pfaffian(full ^ source)/orientation)
            if direct.get(source,Fraction(0)) != expected:
                raise AssertionError((name,"source coefficient",source))
        pf = pfaffian(full)
        if pf*pf != frac(fixture.det()):
            raise AssertionError("full determinant/Pfaffian mismatch")
        if name.startswith("singular") and (pf != 0 or not any(direct.get(mask,0) for mask in range(1<<12) if mask.bit_count()==2)):
            raise AssertionError("singular complete-source control failed")
        check("all_source_Berezin_and_Pfaffian_"+name, True,
              {"Majorana_coordinates":12,"source_subsets":4096,
               "all_spinor_positions":4,"all_colors":3,"uses_matrix_inverse":False,
               "action_convention":"exp(-psi (C D) psi/2 + eta psi)",
               "canonical_oriented_measure_divisor_Pf_C":str(orientation),
               "vacuum_Pfaffian_zero":pf==0})
        total_subsets += 1 << 12
    return total_subsets


def haar_checks():
    check("exact_normalized_SU2_Haar_moments",
          haar_moment([0,0,0,0]) == 1 and haar_moment([2,0,0,0]) == Fraction(1,4)
          and haar_moment([4,0,0,0]) == Fraction(1,8)
          and haar_moment([2,2,0,0]) == Fraction(1,24)
          and haar_moment([3,2,0,0]) == 0)
    variables = 6
    norm = add(*(power(variable(2+j,variables),2,variables) for j in range(4)))
    check("complete_four_coordinate_sphere_relations",
          all(integrate_haar(power(norm,k,variables),1)==constant(1,2) for k in range(7)),
          {"full_sphere_relation_powers":list(range(7)),"coordinates_per_link":4})
    # This is the original two-independent-integrals structure, tested exactly.
    q0sq = power(variable(2,6),2,6)
    q1sq = power(variable(3,6),2,6)
    c1plus = scale(q1sq,2)
    c2plus = constant(Fraction(2,5),6)
    amplitudes = [q0sq,c1plus,{},q0sq,c2plus,{}]
    integrated = [integrate_haar(poly,1) for poly in amplitudes]
    correct = evaluate(raw_wronskian(integrated),[0,0])
    incorrectly_shared = evaluate(integrate_haar(raw_wronskian(amplitudes),1),[0,0])
    q0first = power(variable(2,10),2,10)
    q1second = power(variable(7,10),2,10)
    separate = integrate_haar(multiply(q0first,add(q1second,constant(Fraction(-1,5),10))),2)
    check("independent_integrals_sign_reversal_control",
          correct == Fraction(1,80) and incorrectly_shared == Fraction(-1,120)
          and evaluate(separate,[0,0]) == correct,
          {"correct_independent_W":"1/80","incorrect_shared_history_W":"-1/120",
           "independent_links":2})


def remainder_and_error_checks():
    examples = []
    for x in (Fraction(0),Fraction(1,2),Fraction(3),Fraction(12)):
        independent_low,independent_high = exp_minus_independent_interval(x)
        for order in (0,1,2,5,13):
            polynomial = sum(((-x)**j/math.factorial(j) for j in range(order+1)),Fraction(0))
            tail = x**(order+1)/math.factorial(order+1)
            # An independently derived positive-series interval lies inside
            # the global Lagrange-remainder enclosure of exp(-x).
            if not (polynomial-tail <= independent_low <= independent_high <= polynomial+tail):
                raise AssertionError(("Taylor enclosure",x,order))
            examples.append([str(x),order])
    check("alternating_exponential_Lagrange_remainder",True,
          {"rational_examples":examples,"independent_reference":"reciprocal positive-series interval"})
    for bound in (Fraction(0),Fraction(1,2),Fraction(3),Fraction(12)):
        for stage in (1,3,8):
            target = Fraction(1,2**stage*12*9)
            order,tail = taylor_order(bound,target)
            if tail != bound**(order+1)/math.factorial(order+1) or tail > target:
                raise AssertionError("Taylor-order selector")
    check("exact_Taylor_order_selector",True,{"action_bounds":["0","1/2","3","12"],"stages":[1,3,8]})
    # The extremal product bound is reached by equal positive amplitudes/errors.
    for majorant in (Fraction(1),Fraction(3),Fraction(17,2)):
        for tail in (Fraction(0),Fraction(1,17),Fraction(1)):
            exact_product_error = (majorant*(1+tail))**2-majorant**2
            if exact_product_error != majorant**2*tail*(2+tail):
                raise AssertionError("product error expansion")
            if 2*exact_product_error > 6*majorant**2*tail:
                raise AssertionError("four half-product bound")
    check("six_readout_raw_W_error_budget",True,
          {"products":4,"factor_per_product":"1/2","bound":"6 M^2 T for 0<=T<=1"})


def rectangle_engine_checks():
    variables = 6
    one = constant(1,variables)
    m = variable(0,variables)
    beta = variable(1,variables)
    q0 = variable(2,variables)
    q1 = variable(3,variables)
    exponent = scale(multiply(beta,add(one,scale(q0,-1))),Fraction(1,8))
    z = add(one,power(m,2,variables),power(q1,2,variables))
    c2 = add(one,multiply(m,q0))
    integrands = [z,m,scale(m,Fraction(1,2)),scale(m,Fraction(-1,2)),
                  c2,constant(Fraction(1,2),variables),constant(Fraction(3,2),variables)]
    majorant = Fraction(3)
    check("complete_seven_integrand_coefficient_majorant",
          all(coefficient_bound(poly,[1]*variables) <= majorant for poly in integrands),
          {"includes":"Z and all six time readouts","majorant":"3"})
    rectangle = [(Fraction(-1,8),Fraction(1,8)),(Fraction(1),Fraction(2))]
    trials = []
    for stage in range(1,9):
        result = certificate_stage(integrands,exponent,Fraction(1,2),majorant,rectangle,stage)
        trials.append(result)
        if result["accepted"]:
            break
    check("terminating_generic_positive_rectangle_fixture",trials[-1]["accepted"],
          {"fixture_is_original_N36":False,"accepted_stage":trials[-1]["stage"],
           "rectangle":[[str(a),str(b)] for a,b in rectangle]})
    check("accepted_lower_margin_and_all_error_budgets",
          Fraction(trials[-1]["Z_lower_if_accepted"]) > 0
          and Fraction(trials[-1]["normalized_W_lower_if_accepted"]) > 0,
          {"Z_lower":trials[-1]["Z_lower_if_accepted"],
           "normalized_W_lower":trials[-1]["normalized_W_lower_if_accepted"]})
    # Exact-zero W must never be accepted just from Z positivity.
    zero_w_integrands = [z]+[{} for _ in range(6)]
    rejected = [certificate_stage(zero_w_integrands,exponent,Fraction(1,2),majorant,rectangle,k)
                for k in (1,2,3,4)]
    check("zero_W_does_not_terminate_as_positive",all(not r["accepted"] for r in rejected),
          {"stages_checked":[1,2,3,4]})
    # Beta-power weighting is required on the actual beta rectangle.
    poly = {(0,5):Fraction(1),(2,1):Fraction(-7)}
    rectangle2 = [(Fraction(-1,2592),Fraction(1,2592)),(Fraction(4),Fraction(48))]
    radii = [max(abs(a),abs(b)) for a,b in rectangle2]
    bound = coefficient_bound(derivative(poly,1),radii)
    exact_at_boundary = abs(evaluate(derivative(poly,1),[Fraction(0),Fraction(48)]))
    check("beta_weighted_derivative_bound_on_original_type_rectangle",
          bound >= exact_at_boundary and exact_at_boundary > coefficient_bound(derivative(poly,1),[1,1]),
          {"beta_upper":"48","derivative_coefficient_bound":str(bound)})
    return trials


def complete_response_and_graph_checks():
    # Arbitrary finite Laurent source coefficients keep their real/imaginary
    # rational parts. Negative beta powers use Re(beta)>=3, never beta=0.
    terms = {(2,-3,1,0,0,0):(Fraction(0),Fraction(3)),
             (1,2,0,2,0,0):(Fraction(-2),Fraction(5)),
             (0,-1,0,0,0,0):(Fraction(7),Fraction(-1))}
    cutoff = 36
    source_bound = sum((abs(real)+abs(imag))*((4*cutoff+1)**powers[1] if powers[1]>=0 else 1)
                       for powers,(real,imag) in terms.items())
    arguments = [sp.Rational(1,4)+sp.I*sp.Rational(1,8),3+sp.I*sp.Rational(1,2),
                 sp.Rational(3,5),sp.Rational(4,5),0,0]
    value = sum((sp.Rational(real.numerator,real.denominator)
                 +sp.I*sp.Rational(imag.numerator,imag.denominator))
                *sp.prod(argument**p for argument,p in zip(arguments,powers))
                for powers,(real,imag) in terms.items())
    modulus_squared = sp.simplify(value*sp.conjugate(value))
    check("Gaussian_rational_Laurent_source_majorant",
          modulus_squared <= source_bound**2,
          {"positive_and_negative_beta_powers":True,"majorant":str(source_bound),
           "beta_real_part_lower":"3","zero_beta_excluded":True})
    m,beta = sp.symbols("m beta")
    symbolic = sum((sp.Rational(real.numerator,real.denominator)
                    +sp.I*sp.Rational(imag.numerator,imag.denominator))
                   *m**powers[0]*beta**powers[1]
                   for powers,(real,imag) in terms.items())
    for p,q in itertools.product(range(4),repeat=2):
        expected = 0
        for powers,(real,imag) in terms.items():
            if p > powers[0]:
                continue
            factor_m = math.prod(range(powers[0]-p+1,powers[0]+1))
            factor_beta = math.prod(powers[1]-j for j in range(q))
            expected += (sp.Rational(real.numerator,real.denominator)
                         +sp.I*sp.Rational(imag.numerator,imag.denominator))*factor_m*factor_beta*m**(powers[0]-p)*beta**(powers[1]-q)
        if sp.simplify(sp.diff(symbolic,m,p,beta,q)-expected) != 0:
            raise AssertionError("explicit Laurent contact derivative")
    check("complete_explicit_Laurent_contact_derivatives",True,
          {"mass_orders":[0,1,2,3],"beta_orders":[0,1,2,3]})
    zlower = Fraction(1,2048)
    zmajorant = Fraction(17)
    rho = min(Fraction(1,2),zlower/(4*zmajorant*(6*cutoff**4+12*cutoff**4)))
    variation = rho*zmajorant*(6*cutoff**4+12*cutoff**4)
    check("partition_product_disk_all_admissions",
          Fraction(1,2592)+rho < 1 and 4-rho >= 3
          and 4*cutoff+rho <= 4*cutoff+1 and variation <= zlower/4
          and zlower-variation >= 3*zlower/4,
          {"N":cutoff,"rho":str(rho),"partition_lower":str(zlower)})
    alpha = 6*cutoff**4*zmajorant
    beta_coefficient = 12*cutoff**4*zmajorant
    for p,q in itertools.product(range(7),repeat=2):
        exact_jet = math.factorial(p+q)*alpha**p*beta_coefficient**q/zlower**(p+q+1)
        cauchy_bound = Fraction(2,zlower)*math.factorial(p)*math.factorial(q)*rho**(-p-q)
        if exact_jet > cauchy_bound:
            raise AssertionError("mixed normalized inverse jet budget")
    check("mixed_normalized_response_Cauchy_budget",True,
          {"exact_fixture":"1/(partition_lower + alpha*m + beta_coefficient*beta)",
           "orders_per_parameter":list(range(7)),"mixed_orders":49})
    ratio_cases = 0
    for lower,zbound,source_bound in itertools.product(
            (Fraction(1,17),Fraction(1,4)),(Fraction(3),Fraction(7)),
            (Fraction(2),Fraction(5))):
        tail = min(lower/(2*zbound),Fraction(1,16))
        budget = 2*source_bound*tail*(lower+zbound)/lower**2
        for partition,source,zsign,ssign in itertools.product(
                (lower,2*lower,zbound),(-source_bound,Fraction(0),source_bound),(-1,1),(-1,1)):
            approximate_partition = partition+zsign*zbound*tail
            approximate_source = source+ssign*source_bound*tail
            error = abs(approximate_source/approximate_partition-source/partition)
            if approximate_partition < lower/2 or error > budget:
                raise AssertionError("complete raw-to-normalized enclosure")
            ratio_cases += 1
    check("complete_raw_to_normalized_signed_error_budget",True,
          {"rational_cases":ratio_cases,"signed_sources_retained":True,
           "admission":"T<=L/(2 M_Z)",
           "absolute_error":"2 M_source T (L+M_Z)/L^2"})
    c1,c2,tau1,tau2,s1,s2,mass,mixing = sp.symbols("c1 c2 tau1 tau2 s1 s2 mass mixing")
    delta = c1*tau2-c2*tau1
    wronskian = c1*(s2+2*tau2)-c2*(s1+2*tau1)
    e1 = s1+mixing*tau1+mass*c1
    e2 = s2+mixing*tau2+mass*c2
    identity = (2-mixing)*delta-wronskian+c1*e2-c2*e1
    original_mass = (s2*tau1-s1*tau2)/delta
    original_mixing = (s1*c2-s2*c1)/delta
    check("exact_complete_original_graph_identities",
          sp.expand(identity)==0
          and sp.simplify(original_mass-mass-(e2*tau1-e1*tau2)/delta)==0
          and sp.simplify(original_mixing-mixing-(e1*c2-e2*c1)/delta)==0
          and sp.simplify(e1.subs({mass:original_mass,mixing:original_mixing}))==0
          and sp.simplify(e2.subs({mass:original_mass,mixing:original_mixing}))==0,
          {"graph_coordinates":["original mixing","original physical mass"],
           "bare_mass_domain_unchanged":True})
    parameter_cases = 0
    for cutoff,coordinate_box,current,margin,eta in itertools.product(
            (36,72),(1,2,10,100),(Fraction(1),Fraction(7)),
            (Fraction(1,144),Fraction(1,2**30)),(Fraction(1,7),Fraction(1,1000))):
        epsilon = min(margin/(4*current),eta*margin/(4*cutoff*(2+coordinate_box)*current))
        denominator = margin/(2*(2+coordinate_box))
        mass_error = 2*current*epsilon/denominator
        if 2*current*epsilon > margin/2 or mass_error > eta/cutoff:
            raise AssertionError("candidate graph precision")
        local_radius = min(rho/2,denominator*rho/(64*current**2))
        local_change = 16*local_radius*current**2/rho
        if local_radius > rho/2 or local_change > denominator/4 or denominator-local_change < denominator/2:
            raise AssertionError("quotient response neighborhood")
        parameter_cases += 1
    check("exhaustive_coordinate_box_precision_and_quotient_disk_budgets",True,
          {"rational_parameter_cases":parameter_cases,"box_sizes":[1,2,10,100],
           "mass_error":"at most eta/N","no_bound_on_all_finite_mixing_values_assumed":True})
    def logarithm_interval(integer,order):
        x = Fraction(integer-1,integer+1)
        lower = 2*sum((x**(2*j+1)/Fraction(2*j+1) for j in range(order+1)),Fraction(0))
        tail = 2*x**(2*order+3)/(Fraction(2*order+3)*(1-x*x))
        return lower,lower+tail
    for square in (36,64,100):
        root = math.isqrt(square)
        tight_low,tight_high = logarithm_interval(root,200)
        tight_low *= 2
        tight_high *= 2
        previous = None
        for order in (0,1,4,12):
            lower,upper = logarithm_interval(square,order)
            if not lower <= tight_low <= tight_high <= upper:
                raise AssertionError("exact running-coupling enclosure")
            if previous and not (lower >= previous[0] and upper <= previous[1]):
                raise AssertionError("logarithm intervals not nested")
            previous = lower,upper
    check("certified_exact_running_coupling_interval",True,
          {"integer_arguments":[36,64,100],"independent_check":"log(a^2)=2 log(a)",
           "coupling_not_rounded":True})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    haar_checks()
    full_sources = full_majorana_fixtures()
    remainder_and_error_checks()
    trials = rectangle_engine_checks()
    complete_response_and_graph_checks()
    data = Path(__file__).read_bytes()
    result = {
        "schema":"exact-conditioning-engine-checks-v1",
        "human_operator":"Li Botao",
        "author":"ChatGPT, GPT-6 Astra Pro, /root/normalization",
        "input_commit":"f368a97fba6afa57ba472e898fe71144a4a1aa5d",
        "verifier_sha256":hashlib.sha256(data).hexdigest(),
        "sympy_version":sp.__version__,
        "primary_grouped_check_count":len(CHECKS),
        "all_passed":all(c["passed"] for c in CHECKS),
        "checks":CHECKS,
        "complete_source_subsets_checked":full_sources,
        "generic_rectangle_stages":trials,
        "original_N36_integral_evaluated":False,
        "scope":"Exact generic finite certificate operations and complete finite Grassmann/Pfaffian fixtures only. The separate analytic theorem proves termination for original Wilson parameters from actual strict positivity. These fixtures supply no original-model numerical lower margin.",
        "physical_integrals_kept_independent":True,
        "Taylor_remainders_retained":True
    }
    target = ROOT/"exact_conditioning_engine_certificate.json"
    if args.check and result != json.loads(target.read_text()):
        raise AssertionError("frozen engine certificate mismatch")
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+"\n")
    elif not args.check:
        target.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"all_passed":result["all_passed"],"primary_grouped_check_count":len(CHECKS),
                      "source_subsets":full_sources,"generic_accepted_stage":trials[-1]["stage"],
                      "original_N36_integral_evaluated":False,"frozen_certificate_checked":args.check}))


if __name__ == "__main__":
    main()
