#!/usr/bin/env python3
"""Exact finite controls for open_covariance_supplier.md.

Full spin-color gauge jets and source quadratic matrices are checked in
an auxiliary finite Gaussian. Spatial grouping is a separate exact finite
matrix identity. The analytic theorem, not these controls, supplies actual
all-volume bare-Wilson locality and October support prices.
"""

import argparse
from fractions import Fraction as F
from functools import lru_cache
import hashlib
from itertools import product
import json
from pathlib import Path

import sympy as sp


def clean(a):
    return a.applyfunc(sp.expand)


def constant(a):
    return [a]+[sp.zeros(*a.shape) for _ in range(3)]


def add(a, b):
    return [clean(x+y) for x, y in zip(a, b)]


def scale(k, a):
    return [clean(k*x) for x in a]


def transpose(a):
    return [x.T for x in a]


def multiply(a, b):
    out = [sp.zeros(a[0].rows, b[0].cols) for _ in range(4)]
    for i, j in product(range(4), repeat=2):
        if i & j == 0:
            out[i | j] += a[i]*b[j]
    return [clean(x) for x in out]


def inverse(a):
    inv = a[0].inv(method="DM")
    first = clean(-inv*a[1]*inv)
    second = clean(-inv*a[2]*inv)
    mixed = clean(inv*a[1]*inv*a[2]*inv
                  +inv*a[2]*inv*a[1]*inv-inv*a[3]*inv)
    result = [inv, first, second, mixed]
    assert multiply(a, result) == constant(sp.eye(a[0].rows))
    assert multiply(result, a) == constant(sp.eye(a[0].rows))
    return result


def kron(a, b):
    return [sp.kronecker_product(x, b) for x in a]


def pfaffian(a):
    assert a+a.T == sp.zeros(a.rows)

    @lru_cache(None)
    def value(indices):
        if not indices:
            return sp.Integer(1)
        first = indices[0]
        total = 0
        for j in range(1, len(indices)):
            if a[first, indices[j]]:
                rest = indices[1:j]+indices[j+1:]
                total += (-1)**(j+1)*a[first, indices[j]]*value(rest)
        return sp.expand(total)

    return value(tuple(range(a.rows)))


def full_gauge_and_sources():
    identity = sp.eye(2)
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma = [sp.kronecker_product(sigma[2], identity)]
    gamma += [-sp.kronecker_product(sigma[1], x) for x in sigma]
    charge4 = sp.kronecker_product(sigma[0], sp.I*sigma[1])
    charge = sp.kronecker_product(sp.eye(3), charge4)
    spin5 = gamma[0]*gamma[1]*gamma[2]*gamma[3]
    reality = sp.kronecker_product(sp.eye(3), charge4*spin5)
    generators = [sp.Matrix([[0, 0, 0], [0, 0, -1], [0, 1, 0]]),
                  sp.Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])]
    c, s = sp.Rational(-7, 25), sp.Rational(24, 25)
    rotation = sp.Matrix([[c, -s, 0], [s, c, 0], [0, 0, 1]])
    second_rotation = sp.Matrix([[c, 0, s], [0, 1, 0], [-s, 0, c]])
    first, second = generators
    # [A1,A2] means exp(z2 A2) exp(z1 A1), in that literal order.
    link = [rotation, first*rotation, second*rotation, second*first*rotation]
    assert multiply(transpose(link), link) == constant(sp.eye(3))
    assert multiply(link, transpose(link)) == constant(sp.eye(3))
    assert link[3] != first*second*rotation
    q = scale(sp.Rational(1, 3), add(add(constant(sp.eye(3)), link),
                                     constant(second_rotation)))
    full_q = kron(q, sp.eye(4))
    links = [constant(-sp.eye(3)), link,
             constant(second_rotation), constant(sp.eye(3))]
    d = constant(4*sp.eye(12))
    for mu, link_mu in enumerate(links):
        d = add(d, scale(sp.Rational(-1, 2),
                         add(kron(link_mu, sp.eye(4)-gamma[mu]),
                             kron(transpose(link_mu), sp.eye(4)+gamma[mu]))))
    matrix = add(d, multiply(transpose(full_q), full_q))
    for coefficient in matrix:
        assert clean(charge*coefficient+(charge*coefficient).T) == sp.zeros(12)
        assert clean(reality*coefficient*reality.inv()-sp.conjugate(coefficient)) == sp.zeros(12)
    inv = inverse(matrix)
    pfc, pfm = pfaffian(charge), pfaffian(clean(charge*matrix[0]))
    assert pfc == -1 and pfm/pfc > 0
    covariance = multiply(inv, constant(charge.inv()))
    assert pfaffian(covariance[0]) == 1/pfm

    records = []
    for ratio in (3, 5):
        cross = scale(-sp.sqrt(ratio),
                      multiply(transpose(full_q), constant(charge)))
        # Eliminate the twelve integrated Majorana variables in the full
        # 36-generator quadratic form: 12 fine, 12 retained, 12 original tags.
        xx = add(constant(ratio*charge),
                 multiply(multiply(transpose(cross), covariance), cross))
        xe = multiply(transpose(cross), covariance)
        ee = covariance
        assembled_xx = multiply(constant(ratio*charge),
                               add(constant(sp.eye(12)), scale(-1,
                                   multiply(multiply(full_q, inv), transpose(full_q)))))
        assembled_xe = scale(sp.sqrt(ratio), multiply(full_q, transpose(inv)))
        assert xx == assembled_xx and xe == assembled_xe
        for jet in range(4):
            source_matrix = xx[jet].row_join(xe[jet]).col_join(
                (-xe[jet].T).row_join(ee[jet]))
            assert clean(source_matrix+source_matrix.T) == sp.zeros(24)
        # The complete saturated external coefficient is checked by an
        # exact Pfaffian Schur factorization, without enumerating 2^24 slots.
        reduced = clean(xx[0]+xe[0]*(ee[0].inv(method="DM"))*xe[0].T)
        assert reduced == ratio*charge
        saturated = pfaffian(ee[0])*pfaffian(reduced)
        body = sp.Rational(1, ratio**6)*pfm/pfc
        assert sp.simplify(body*saturated) == 1
        # Exact first/mixed source and operator derivatives are every
        # coefficient of the ordered gauge jet, not a finite difference.
        records.append({"ratio": ratio, "fine_majorana_coordinates": 12,
                        "retained_majorana_coordinates": 12,
                        "original_source_coordinates": 12,
                        "external_quadratic_entries_per_jet": 24**2,
                        "ordered_gauge_jet_coefficients": 4,
                        "complete_source_quadratic_identity": True,
                        "normalized_saturated_external_coefficient_times_body": "1",
                        "physical_body": str(body)})
    return {"fixture": "Auxiliary full-spin/color one-site Wilson Gaussian with a real spin-trivial contraction; not an October lattice/block realization",
            "noncommuting_ordered_left_increment": True,
            "inverse_jet_both_products_identity": True,
            "Majorana_skew_and_quaternionic_reality_all_jets": True,
            "physical_pfaffian_ratio": str(pfm/pfc), "source_cases": records}


def exact_open_words():
    # Three spatial sites, tensored with all twelve spin-color coordinates.
    # The exact tensor identity retains them; this is an algebraic fixture.
    t = sp.Matrix([[sp.Rational(1, 3), sp.Rational(1, 7), 0],
                   [sp.Rational(-1, 11), sp.Rational(1, 4), sp.Rational(1, 9)],
                   [0, sp.Rational(1, 13), sp.Rational(1, 5)]])
    projections = [sp.diag(*(int(i == a) for i in range(3))) for a in range(3)]
    s = 2
    records = []
    for n in range(4):
        for residue in range(s):
            total = sp.zeros(3)
            nonzero = 0
            for word in product(range(3), repeat=n+2):
                term = projections[word[0]]*(t**residue)*projections[word[1]]
                for index in range(1, n+1):
                    term = term*(t**s)*projections[word[index+1]]
                if term != sp.zeros(3):
                    nonzero += 1
                    total += term
            assert total == t**(n*s+residue)
            if n == residue == 0:
                assert nonzero == 3 and total == sp.eye(3)
            records.append({"n": n, "residue": residue,
                            "power": n*s+residue, "nonzero_open_words": nonzero,
                            "endpoint_projection_factors": n+2,
                            "complete_36_coordinate_tensor_identity": True})
    direct = sum((t**k for k in range(8)), sp.zeros(3))
    grouped = (sp.eye(3)+t)*sum((t**(s*n) for n in range(4)), sp.zeros(3))
    assert direct == grouped
    assert direct != sum((t**(s*n) for n in range(4)), sp.zeros(3))
    return records


def rational_constants():
    rows = []
    for ratio in (3, 5, 7, 9, 17, 33, 65):
        gamma = F(2, ratio**3*(ratio**2-1))
        eps = gamma/(32*ratio)
        perturb = 8*eps+(1+eps)**(4*(ratio-1))-1
        assert perturb <= gamma/4
        assert (1+eps)**(2*(ratio-1)) <= 2
        rho = 1-gamma**2/400
        assert 0 < rho < 1
        # An explicit sufficient a_B < 1/2 example at kappa=1.
        target = F(2800, 1)/(gamma**2)
        group = (target.numerator+target.denominator-1)//target.denominator
        B = 2*ratio*group
        assert (2*B+1)//(4*ratio) == group
        assert gamma**2*group/400 >= 7
        # exp(6)>162 using only a positive exact Taylor partial sum.
        exponential_lower = sum((F(6)**k/sp.factorial(k) for k in range(6)), F(0))
        assert exponential_lower > 162
        rows.append({"L": ratio, "gamma": str(gamma), "rho": str(rho),
                     "link_radius": str(eps), "group_s_at_kappa1": group,
                     "native_B": B, "a_B_less_than_half_certified": True})
    assert rows[0]["rho"] == "4665599/4665600"
    # Coefficientwise rising-factorial majorant used by the rooted sum.
    for power in range(19):
        for n in range(1, 41):
            rising = 1
            for offset in range(power):
                rising *= n+offset
            assert n**power <= rising
            assert (n+2)**power <= 3**power*n**power
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    source = full_gauge_and_sources()
    words = exact_open_words()
    constants = rational_constants()
    path = Path(__file__).resolve()
    result = {"schema": 1, "status": "PASS", "task": "W5 Issue119 actual bare operator supplier",
              "human_operator": "Li Botao", "author": "ChatGPT, GPT-6 Astra Pro, uniform_block agent",
              "arithmetic": "Exact rationals, Gaussian rationals and square roots in SymPy",
              "sympy": sp.__version__,
              "main_pin": "8a3955f7e378c1e7779e4e9123f4a83a8ce63e84",
              "W2_pin": "72cd7b4a952082f23555239bfa7ea9eef3b4bca4",
              "proof_sha256": hashlib.sha256(path.with_name("open_covariance_supplier.md").read_bytes()).hexdigest(),
              "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
              "full_gauge_source_jet_fixture": source, "open_word_cases": words,
              "exact_ratio_constants": constants,
              "scope": "Finite algebra/constant controls; the written proof supplies actual all-volume bare locality, analytic germs and support prices.",
              "excluded_claims": ["enumeration of all 2^24 external monomials", "actual complete Calendar/Fits instance",
                                  "conditional gauge correlation decay", "actual later input closure", "new milestone credit", "Lean verification"]}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": "PASS", "full_spin_color_gauge_source_cases": len(source["source_cases"]),
                      "ordered_gauge_jets_per_case": 4, "open_word_cases": len(words),
                      "exact_ratio_cases": len(constants)}))


if __name__ == "__main__":
    main()
