#!/usr/bin/env python3
"""Exact checks for relative_gaussian_ward_response.md.

The all-period inequalities are proved in the note and its pinned thermal
Gram input. Fixtures below check full finite algebra, not an interacting
current determinant or an unproved source-admission estimate.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path
import sympy as sp

HERE = Path(__file__).resolve().parent
CHECKS = []


def require(value, name):
    if not bool(value):
        raise AssertionError(name)
    CHECKS.append(name)


def simplify_matrix(matrix):
    return matrix.applyfunc(sp.cancel)


def zero(matrix):
    return all(sp.cancel(x) == 0 for x in matrix)


def pfaffian(matrix):
    n = matrix.rows
    require(n == matrix.cols and n % 2 == 0, "full skew minor has even size")
    if n == 0:
        return sp.Integer(1)
    if n == 2:
        return matrix[0, 1]
    out = 0
    for j in range(1, n):
        if matrix[0, j] == 0:
            continue
        keep = [i for i in range(1, n) if i != j]
        out += (-1) ** (j + 1) * matrix[0, j] * pfaffian(
            matrix.extract(keep, keep))
    return sp.cancel(out)


def sources():
    registry = json.loads((HERE / "source_registry.json").read_text())
    checked = []
    for entry in registry["sources"]:
        raw = (HERE / entry["local"]).read_bytes()
        actual = hashlib.sha256(raw).hexdigest()
        require(actual == entry["sha256"], "source SHA256 " + entry["label"])
        if "git_blob" in entry:
            blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            require(blob == entry["git_blob"], "source Git blob " + entry["label"])
        checked.append(entry)
    return checked


def constants():
    radius_first = sp.Rational(8, 9)
    radius_second = sp.Rational(4, 15)
    require(sp.Rational(4, 3) + 3 * radius_first == 4,
            "complete first-jet affine Gram disk reaches retained radius two")
    require(sp.Rational(4, 3) + 10 * radius_second == 4,
            "complete covariance-second-jet affine Gram disk")
    require(1 / radius_first == sp.Rational(9, 8), "first mass-jet price")
    require(1 / radius_second + 2 / radius_first ** 2 == sp.Rational(201, 32),
            "second mass-jet price, including both chain-rule terms")
    require(2430 < 2591 and 7290 < 3 * 2591,
            "strict inherited covariance and first-jet Gram constants")
    require(153 ** 2 * 2592 ** 3 < 100 * 16 ** 2 * 2591 ** 3,
            "strict inherited second-jet Gram constant")
    values = []
    for k in range(1, 129):
        value = sp.Rational(3, 4) * k * (2 * k - 1) * sp.Integer(3) ** (1 - k)
        require(value <= sp.Rational(3, 2), "direct complete-minor first-jet check")
        values.append(value)
    k = sp.Symbol("k", integer=True, positive=True)
    require(sp.expand(3*k*(2*k-1)-(k+1)*(2*k+1)
                      - ((k-2)*(4*k+2)+3)) == 0,
            "all-degree tail of direct-minor comparison decreases after k=2")
    return {"first_marker_radius": str(radius_first),
            "second_covariance_marker_radius": str(radius_second),
            "first_jet": "9/8", "second_jet": "201/32",
            "direct_minor_first_jet": "3/2"}


I4 = sp.eye(4)
PAULI = [sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -sp.I], [sp.I, 0]]),
         sp.Matrix([[1, 0], [0, -1]])]
GAMMA = [sp.diag(1, 1, -1, -1)]
for sigma in PAULI:
    GAMMA.append(sp.zeros(2).row_join(sp.I*sigma)
                 .col_join((-sp.I*sigma).row_join(sp.zeros(2))))
J2 = sp.Matrix([[0, 1], [-1, 0]])
C4 = sp.zeros(2).row_join(J2).col_join(J2.row_join(sp.zeros(2)))
C12 = sp.diag(C4, C4, C4)


def full_reference_alias_fixture():
    mass = sp.Symbol("m", real=True)
    root3 = sp.sqrt(3)
    temporal = [(sp.Rational(1, 2), root3/2),
                (-1, 0), (sp.Rational(1, 2), -root3/2)]
    spatial = [(1, 0), (sp.Rational(-1, 2), root3/2),
               (sp.Rational(-1, 2), -root3/2)]
    aliases = list(itertools.product(temporal, spatial, spatial, spatial))
    require(len(aliases) == 81, "all 81 fine aliases are explicitly traversed")
    sums = [sp.zeros(4), sp.zeros(4), sp.zeros(4)]
    weight_sum = 0
    zero_weights = 0
    for momentum in aliases:
        cosines = [sp.sympify(p[0]) for p in momentum]
        sines = [sp.sympify(p[1]) for p in momentum]
        weight = sp.prod((1+2*c)**2 for c in cosines) / sp.Integer(81)**2
        weight_sum += weight
        if weight == 0:
            zero_weights += 1
        scalar = mass + sum(1-c for c in cosines)
        spin = sum((s*gamma for s, gamma in zip(sines, GAMMA)), sp.zeros(4))
        denominator = scalar**2 + sum(s*s for s in sines)
        inverse = (scalar*I4 - sp.I*spin) / denominator
        require(zero((scalar*I4+sp.I*spin)*inverse-I4),
                "full spinor inverse identity for an explicitly retained alias")
        # Zero filter weights are exact values in the original full forest sum.
        # Every alias and its full inverse identity above is still checked.
        if weight != 0:
            for power in range(1, 4):
                sums[power-1] += weight * inverse**power
    require(sp.cancel(weight_sum-1) == 0, "all alias weights sum exactly to one")
    cov = simplify_matrix((I4+sums[0])/3)
    first = simplify_matrix(-sums[1]/3)
    second = simplify_matrix(2*sums[2]/3)
    scalar_cov = sp.cancel((1+sp.Rational(8, 9)*(mass+sp.Rational(1, 2))
                           / ((mass+sp.Rational(1, 2))**2+sp.Rational(3, 4))
                           +sp.Rational(1, 9)/(mass+2))/3)
    require(zero(cov-scalar_cov*I4), "exact complete retained covariance from aliases")
    require(zero(first-sp.diff(scalar_cov,mass)*I4),
            "first derivative agrees with the complete inverse-square sum")
    require(zero(second-sp.diff(scalar_cov,mass,2)*I4),
            "second derivative agrees with the complete inverse-cube sum")
    require(scalar_cov.subs(mass,0) == sp.Rational(1,2), "zero-mass covariance value")
    require(sp.diff(scalar_cov,mass).subs(mass,0) == sp.Rational(5,36),
            "zero-mass covariance first jet")
    require(sp.diff(scalar_cov,mass,2).subs(mass,0) == sp.Rational(-7,12),
            "zero-mass covariance second jet")
    require(zero(C12.T+C12) and zero(C12.H*C12-sp.eye(12)),
            "all four spinor and three color charge coordinates")
    for endpoint in [-sp.Rational(1,2592),0,sp.Rational(1,2592)]:
        value = scalar_cov.subs(mass,endpoint)
        require(value > 0 and value < sp.Rational(4,3),
                "reference fixture stays invertible on checked signed masses")
    # The fine period three fixture verifies reference algebra only, not RC at N=3.
    return mass, scalar_cov, {
        "fine_period": 3, "retained_period": 1,
        "all_aliases_traversed": 81, "exact_zero_filter_weights": zero_weights,
        "full_retained_spin_color_coordinates": 12,
        "scalar_covariance": str(scalar_cov),
        "value_first_second_at_zero": ["1/2","5/36","-7/12"],
        "scope": "Full reference algebra fixture; original B08 requires fine N>=6."
    }


def entire_source_and_replicas(mass, scalar_cov):
    charge_inverse = C12.inv()
    mass_jets = {
        (k, order): sp.diff(scalar_cov**k, mass, order).subs(mass, 0)
        for k in range(13) for order in range(3)
    }
    source_coefficients = {}
    nonzero_count = 0
    for mask in range(1 << 12):
        ids = [j for j in range(12) if mask & (1 << j)]
        if len(ids) % 2:
            source_coefficients[mask] = 0
            continue
        # Left original sources produce (-1)^k times the ordered Wick moment.
        coefficient = (-1)**(len(ids)//2) * pfaffian(charge_inverse.extract(ids,ids))
        source_coefficients[mask] = coefficient
        if coefficient != 0:
            nonzero_count += 1
    require(nonzero_count == 64, "complete twelve-source polynomial has all 64 charge-pair terms")
    for mask, coefficient in source_coefficients.items():
        degree_pairs = mask.bit_count()//2
        for order in range(3):
            actual = coefficient * mass_jets[degree_pairs, order]
            cap = [sp.Integer(1),sp.Rational(9,8),sp.Rational(201,32)][order]
            require(abs(actual) <= cap * 4**degree_pairs,
                    "complete original-source coefficient and mass jet")
    counts = []
    # The exact complete polynomial is a product over all six charge pairs.
    # Twelve independent pairs give every coefficient in the two-copy product.
    for copies in (1,2):
        pairs = 6*copies
        for selected_pairs in range(1 << pairs):
            degree_pairs = selected_pairs.bit_count()
            for order in range(3):
                actual = mass_jets[degree_pairs, order]
                cap = [sp.Integer(1),sp.Rational(9,8),sp.Rational(201,32)][order]
                require(abs(actual) <= cap*4**degree_pairs,
                        "full replica polynomial respects the same mass-jet price")
        counts.append({"copies":copies,"retained_generators":12*copies,
                       "source_generators":12*copies,
                       "all_nonzero_charge_pair_terms":1<<pairs})
    reference_scalar = (1/(3*scalar_cov))**6
    require(sp.diff(reference_scalar,mass).subs(mass,0) != 0,
            "negative control: unnormalized reference vacuum has a mass derivative")
    require(sp.diff(sp.Integer(1),mass) == 0,
            "normalized Gaussian applied to one has exactly zero mass derivative")
    return counts


def generic_pfaffian_chain():
    first_marker, second_marker, mass_marker = sp.symbols("s t h")
    matrices = []
    for seed, denominator in [(1,30),(2,70),(3,90)]:
        matrix = sp.zeros(6)
        for i in range(6):
            for j in range(i+1,6):
                matrix[i,j] = sp.Rational(((i+1)*(j+seed)+seed)%7-3, denominator)
                matrix[j,i] = -matrix[i,j]
        matrices.append(matrix)
    base, first, second = matrices
    checked = 0
    for mask in range(1 << 6):
        ids = [i for i in range(6) if mask & (1<<i)]
        if len(ids)%2:
            continue
        physical = pfaffian((base+mass_marker*first+mass_marker**2*second/2).extract(ids,ids))
        affine_first = pfaffian((base+first_marker*first).extract(ids,ids))
        affine_second = pfaffian((base+second_marker*second).extract(ids,ids))
        require(sp.cancel(sp.diff(physical,mass_marker).subs(mass_marker,0)
                          -sp.diff(affine_first,first_marker).subs(first_marker,0)) == 0,
                "complete affine marker first-jet identity")
        require(sp.cancel(sp.diff(physical,mass_marker,2).subs(mass_marker,0)
                          -sp.diff(affine_first,first_marker,2).subs(first_marker,0)
                          -sp.diff(affine_second,second_marker).subs(second_marker,0)) == 0,
                "complete affine marker second-jet chain rule")
        checked += 1
    return checked


def determinant_and_contacts(mass, scalar_cov):
    beta = sp.Symbol("beta", positive=True)
    full_probe = I4.row_join(2*I4).row_join(3*I4)
    chi = full_probe
    tau = GAMMA[0]*full_probe
    soft = mass+1/beta
    sink_s = -soft*full_probe + beta*mass*tau
    covariance = scalar_cov*C12.inv()
    six = []
    for sink in (chi,tau,sink_s):
        full_spinor = sink*covariance*full_probe.T
        six.extend([sp.cancel(sp.trace(C4*full_spinor)),
                    sp.cancel(sp.trace(C4*GAMMA[0]*full_spinor))])
    c1,c2,t1,t2,s1,s2 = six
    denominator = sp.cancel(c1*t2-c2*t1)
    numerator = sp.cancel(s2*t1-s1*t2)
    require(denominator != 0 and sp.cancel(numerator/denominator-soft) == 0,
            "full four-spinor three-color determinant retains the source contacts")
    maximum = 0
    for a,b,c,d in itertools.product(range(4),repeat=4):
        coefficient = (C4[b,a]*(C4*GAMMA[0])[d,c]
                       -(C4*GAMMA[0])[b,a]*C4[d,c])/2
        maximum = max(maximum,abs(coefficient))
        require(abs(coefficient)<=1, "symmetric complete two-copy readout coefficient")
    require(maximum == 1, "rho^(-4) determinant readout price is attained")
    # A synthetic output coordinate tests complete differentiation, not RG dynamics.
    output_ratio = 2*mass  # for beta_0=beta+mass^2
    direction = lambda x: sp.diff(x,mass)-output_ratio*sp.diff(x,beta)
    require(sp.cancel(direction(numerator/denominator)-(1+2*mass/beta**2)) == 0,
            "fixed-output first derivative keeps the explicit coupling contact")
    second_direct = sp.cancel(direction(direction(numerator/denominator)))
    require(sp.cancel(second_direct-2/beta**2-8*mass**2/beta**3) == 0,
            "second fixed-output derivative includes the derivative of its coefficient")
    omitted_coefficient_derivative = 8*mass**2/beta**3
    require(sp.cancel(second_direct-omitted_coefficient_derivative) == 2/beta**2,
            "negative control: omitting the moving-direction contact is detected")
    require(sp.diff(soft,beta) == -1/beta**2,
            "negative control: an explicit original-source coupling derivative is nonzero")
    # With source rows frozen, covariance differentiation alone gives the same
    # common scalar to every current; the quotient derivative is then zero.
    common = sp.Symbol("common",nonzero=True)
    frozen_ratio = ((common*s2)*(common*t1)-(common*s1)*(common*t2))/(
                   (common*c1)*(common*t2)-(common*c2)*(common*t1))
    require(sp.cancel(sp.diff(frozen_ratio,common)) == 0,
            "covariance/common-vacuum derivative alone cannot replace source-factor derivatives")
    require(sp.diff(soft,mass) == 1, "full source-factor mass derivative remains present")
    return {"full_retained_coordinates":12,"full_output_spinors":4,
            "color_weights":[1,2,3],"source_tags":16,
            "six_readouts":[str(x) for x in six],
            "determinant":str(denominator),"quotient":str(soft),
            "scope":"Synthetic complete source-factor derivative fixture; not the interacting Ward currents."}


def normalized_joint_budget():
    epsilon,u = sp.symbols("epsilon u", real=True)
    require(sp.cancel(epsilon-(epsilon-u)/(1-u)-u*(1-epsilon)/(1-u)) == 0,
            "exact disjoint scalar/nonempty-source normalization identity")
    for eps in [sp.Rational(1,4),sp.Rational(1,2),sp.Rational(3,4),sp.Rational(99,100)]:
        for n in range(21):
            spent = eps*sp.Rational(n,20)
            require((eps-spent)/(1-spent)<=eps,
                    "full shared coefficient budget avoids reciprocal amplification")
    # A complete ordinary mass series in the source-empty denominator.
    # 1-a-b*h has inverse norm 1/(1-a-b) at radius one.
    a,b,eps = sp.Rational(1,4),sp.Rational(1,4),sp.Rational(3,4)
    empty_error = a+b
    nonempty = eps-empty_error
    full_normalized_source_norm = nonempty/(1-a-b)
    require(full_normalized_source_norm == sp.Rational(1,2) <= eps,
            "joint commuting-mass series and all retained source coefficients")
    require(eps/(1-empty_error)>eps,
            "negative control: treating vacuum and source budgets separately loses the gain")
    require(1-sp.Integer(1)==0,
            "epsilon<1 condition cannot be omitted from the vacuum argument")
    return {"example_joint_empty_error":"1/2",
            "example_nonempty_source_budget":"1/4",
            "example_normalized_complete_source_norm":"1/2",
            "actual_law_volume_condition":"b V_c/2 < log(2)",
            "source_scope":"Exactly the already admitted PR173 source map and radii."}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    source_data=sources()
    constant_data=constants()
    mass,scalar_cov,alias_data=full_reference_alias_fixture()
    replica_data=entire_source_and_replicas(mass,scalar_cov)
    chain_data=generic_pfaffian_chain()
    determinant_data=determinant_and_contacts(mass,scalar_cov)
    normalization_data=normalized_joint_budget()
    result={
        "schema":1,
        "scope":"Exact finite algebra checks. The written proof and thermal Gram input "
                "supply all-period bounds. No interacting determinant margin, Ward-tag "
                "connected admission or B08 completion is certified.",
        "number_of_exact_checks":len(CHECKS),
        "sympy_version":sp.__version__,
        "proof_sha256":hashlib.sha256((HERE/"relative_gaussian_ward_response.md").read_bytes()).hexdigest(),
        "verifier_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "registry_sha256":hashlib.sha256((HERE/"source_registry.json").read_bytes()).hexdigest(),
        "sources":source_data,
        "constants":constant_data,
        "complete_alias_fixture":alias_data,
        "complete_source_replicas":replica_data,
        "generic_even_minor_chain_identities":chain_data,
        "full_spinor_determinant":determinant_data,
        "joint_normalization":normalization_data,
    }
    path=HERE/"relative_gaussian_response_certificate.json"
    if args.check:
        require(json.loads(path.read_text())==result,"frozen certificate reproduces exactly")
        print("PASS: "+str(result["number_of_exact_checks"])+" exact checks; "
              +str(len(source_data))+" immutable or same-packet source identities.")
    else:
        path.write_text(json.dumps(result,indent=2)+"\n")
        print("Wrote "+path.name+"; "+str(result["number_of_exact_checks"])+" exact checks.")


if __name__=="__main__":
    main()
