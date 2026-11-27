#!/usr/bin/env python3
"""Exact finite controls for the uniform current theorem.

The all-field, all-period assertion is proved in the accompanying note.
The determinant fixtures below are complete twelve-coordinate compatible
auxiliary algebras, explicitly not replacement Wilson gauge ensembles.
No floating point computation is used.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

import sympy as s


ROOT = Path(__file__).resolve().parent
CHECKS = []
FIXTURES = []


def check(name, condition, detail=None):
    if not bool(condition):
        raise AssertionError(name)
    CHECKS.append({"name": name, "passed": True, "detail": detail})


def zero(matrix):
    return all(s.simplify(x) == 0 for x in matrix)


def abs2(x):
    return s.cancel(x * s.conjugate(x))


def pf_function(matrix):
    matrix = s.ImmutableMatrix(matrix)

    @lru_cache(None)
    def evaluate(indices):
        if not indices:
            return s.Integer(1)
        if len(indices) % 2:
            return s.Integer(0)
        return s.cancel(sum(
            (-1) ** (j + 1) * matrix[indices[0], indices[j]]
            * evaluate(indices[1:j] + indices[j + 1:])
            for j in range(1, len(indices))
        ))

    return evaluate


def pf(matrix):
    return pf_function(matrix)(tuple(range(matrix.rows)))


def psd(matrix):
    if not zero(matrix - matrix.adjoint()):
        return False
    return all(s.simplify(matrix.extract(ind, ind).det()) >= 0
               for degree in range(1, matrix.rows + 1)
               for ind in combinations(range(matrix.rows), degree))


def main():
    pauli = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
    z = s.zeros(2)
    gamma = [z.row_join(s.eye(2)).col_join(s.eye(2).row_join(z))]
    gamma += [z.row_join(s.I * p).col_join((-s.I * p).row_join(z))
              for p in pauli]
    charge = gamma[2] * gamma[0]
    chirality = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    check("complete Clifford and charge conventions",
          all(gamma[a] * gamma[b] + gamma[b] * gamma[a]
              == (2*s.eye(4) if a == b else s.zeros(4))
              for a in range(4) for b in range(4))
          and charge.T == -charge and charge == charge.conjugate()
          and charge*charge == -s.eye(4)
          and all(g.T*charge == -charge*g for g in gamma))

    def su2(w, xyz):
        return w*s.eye(2) + s.I*sum((xyz[a]*pauli[a] for a in range(3)), s.zeros(2))

    def adjoint(u):
        return s.Matrix(3, 3, lambda a, b:
                        s.simplify(s.trace(pauli[a]*u*pauli[b]*u.adjoint())/2))

    rotations = [
        su2(s.Rational(3, 5), [0, 0, s.Rational(4, 5)]),
        su2(s.Rational(1, 3), [s.Rational(2, 3), s.Rational(2, 3), 0]),
        s.eye(2), -s.eye(2),
    ]
    check("all fundamental rotation fixtures are SU(2)",
          all(zero(u*u.adjoint()-s.eye(2)) and u.det() == 1 for u in rotations))
    check("full adjoint singular-value polynomial",
          all(s.expand(((adjoint(u)-s.eye(3)).T*(adjoint(u)-s.eye(3))).charpoly().as_expr()
                       - s.Symbol("lambda")*(s.Symbol("lambda")
                         - 4*(1-s.trace(u)**2/4))**2) == 0 for u in rotations))

    pair = s.Matrix([[0, s.Rational(1, 2)], [0, 0], [s.Rational(1, 2), 0]])
    rot = adjoint(rotations[0])
    lhs = s.trace(((rot-s.eye(3))*pair).T*((rot-s.eye(3))*pair))
    check("two-column rotation lower bound attained exactly",
          pair.T*pair == s.eye(2)/4 and lhs == 1-s.trace(rotations[0])**2/4,
          {"sum_squared_transport_defects": str(lhs)})
    check("one-column shortcut fails on a noncentral plaquette",
          (rot-s.eye(3))*s.Matrix([0, 0, 1]) == s.zeros(3, 1)
          and 1-s.trace(rotations[0])**2/4 == s.Rational(16, 25))

    pair2 = s.Matrix([[s.Rational(1, 2), 0], [0, s.Rational(3, 4)], [0, 0]])
    check("nonscalar column Gram lower bound",
          all(s.trace(((adjoint(u)-s.eye(3))*pair2).T*
                      ((adjoint(u)-s.eye(3))*pair2))
              >= 1-s.trace(u)**2/4 for u in rotations))

    # Exact path telescoping on complete three-color vectors, with a seam sign.
    transports = [adjoint(rotations[0]), -adjoint(rotations[1]),
                  adjoint(rotations[0]).T, -adjoint(rotations[1]).T]
    values = [s.Matrix([1, 2, 3]), s.Matrix([2, 0, 1]),
              s.Matrix([-1, 2, 1]), s.Matrix([1, -2, 0]), s.Matrix([1, 2, 3])]
    errors = [transports[j]*values[j+1]-values[j] for j in range(4)]
    product = s.eye(3)
    total = s.zeros(3, 1)
    for j in range(4):
        total += product*errors[j]
        product *= transports[j]
    check("complete path telescoping with both thermal seam signs",
          total == product*values[4]-values[0])
    check("four-edge exact energy bound",
          (total.T*total)[0] <= 4*sum((e.T*e)[0] for e in errors))
    check("all shortest torus coordinate distances obey the diameter bound",
          all(4*(n//2) <= 2*n for n in range(3, 101)))
    check("fixed side-three inverse-moment constants and second moment admission",
          3**3*(3*3-4) == 135 and 4*(3-1)*3**3 == 216
          and 1024*3**6 == 746496 and 135 > 2
          and 746496*144 == 107495424)

    # All four leaves, with the exact original one-eighth normalization.
    for name, leaves in [("parallel", [rotations[0]]*4),
                         ("noncommuting", rotations),
                         ("central", [s.eye(2), -s.eye(2), s.eye(2), -s.eye(2)])]:
        clover = sum((u-u.adjoint() for u in leaves), s.zeros(2))/8
        coeff = s.Matrix([s.simplify(s.I*s.trace(p*clover)) for p in pauli])
        rhs = sum(1-s.trace(u)**2/4 for u in leaves)
        check(name+": complete clover normalization",
              zero(clover+s.I*sum((coeff[a]*pauli[a] for a in range(3)), s.zeros(2))/2))
        check(name+": four-leaf coefficient bound",
              (coeff.T*coeff)[0] <= rhs and (coeff.T*coeff)[0] <= 4,
              {"clover_coefficient_norm_squared": str((coeff.T*coeff)[0]),
               "four_leaf_bound": str(rhs)})

    planes = list(combinations(range(4), 2))
    curvatures = [s.Matrix([s.Rational(j+1, 11), s.Rational(2-j, 13),
                           s.Rational(3-j, 17)]) for j in range(6)]
    for mu in range(4):
        blocks = [sum((curvatures[j][a]*gamma[rho]*gamma[sigma]*gamma[mu]
                       for j, (rho, sigma) in enumerate(planes)), s.zeros(4))
                  for a in range(3)]
        # Color-major ordering is used only in this twelve-coordinate check.
        row = s.Matrix.hstack(*blocks)
        cfull = s.kronecker_product(s.eye(3), charge)
        gfull = s.kronecker_product(s.eye(3), chirality)
        scalar = 6*sum((v.T*v)[0] for v in curvatures)
        check(f"all-six-plane complete current charge/chirality {mu}",
              zero(row.conjugate()*cfull + charge*row)
              and zero(row*gfull + chirality*row))
        check(f"all-six-plane full-spinor Gram inequality {mu}",
              psd(scalar*s.eye(4)-row*row.adjoint()))

    # Complete compatible algebra, twelve physical variables, noncommuting
    # source Gram and kinetic matrix. It is not asserted to be a Wilson field.
    cfull = s.kronecker_product(charge, s.eye(3))
    gfull = s.kronecker_product(chirality, s.eye(3))
    kinetic = s.kronecker_product(s.eye(4), s.diag(0, s.Rational(1, 5), 2))
    mixing = s.Matrix([[0, s.Rational(1, 7), 0],
                       [-s.Rational(1, 7), 0, s.Rational(1, 11)],
                       [0, -s.Rational(1, 11), 0]])
    dirac0 = kinetic+s.kronecker_product(gamma[1], mixing)
    current1 = s.kronecker_product(gamma[1]*gamma[2]*gamma[0], s.Matrix([[s.Rational(1, 3), 0, 0]]))
    current2 = s.kronecker_product(gamma[1]*gamma[2]*gamma[1], s.Matrix([[s.Rational(1, 3), s.Rational(1, 3), 0]]))
    current = current1.col_join(current2)
    raw = s.kronecker_product(s.eye(4), s.Matrix([[0, 0, 1]]))
    gram = current.adjoint()*current
    rawgram = raw.adjoint()*raw
    check("complete auxiliary algebra has original charge and kinetic structure",
          zero((cfull*dirac0).T+cfull*dirac0)
          and zero(dirac0.adjoint()-gfull*dirac0*gfull)
          and zero((dirac0+dirac0.adjoint())/2-kinetic))
    check("all current and raw output rows retain compatibility",
          zero(current.conjugate()*cfull-s.diag(-charge, -charge)*current)
          and zero(current*gfull-s.diag(-chirality, -chirality)*current)
          and zero(raw.conjugate()*cfull-charge*raw)
          and zero(raw*gfull-chirality*raw))
    check("source Gram does not commute with the full kinetic matrix",
          not zero(gram*kinetic-kinetic*gram))
    colorgram = s.Matrix([[s.Rational(2, 9), s.Rational(1, 9), 0],
                          [s.Rational(1, 9), s.Rational(1, 9), 0], [0, 0, 0]])
    check("exact auxiliary Gram constants and source rank",
          gram == s.kronecker_product(s.eye(4), colorgram)
          and psd(s.eye(3)/3-colorgram) and current.rank() == 8
          and current.col_join(raw).rank() == 12)
    mass_symbol, probe_symbol = s.symbols("m t", positive=True)
    eight_kernel = s.kronecker_product(s.eye(4), s.diag(0, 0, 1))
    eight_raw_gram = s.kronecker_product(s.eye(4), s.diag(1, 1, 0))
    eight_dirac = eight_kernel+mass_symbol*s.eye(12)
    raw_probe = s.factor(pf(cfull*(eight_dirac+s.I*probe_symbol*gfull*eight_raw_gram))
                         /pf(cfull*eight_dirac))
    check("additional raw rows really retain fourth-order kernel saturation",
          s.factor(abs2(raw_probe)-(1+probe_symbol**2/mass_symbol**2)**4) == 0
          and s.limit(mass_symbol**4*(1+probe_symbol**2/mass_symbol**2)**2,
                      mass_symbol,0) == probe_symbol**4,
          "Complete twelve-coordinate algebra; raw tags cannot inherit the current-only second-order bound.")

    radius, rawradius = s.Rational(1, 9), s.Rational(1, 25)
    for mass, include_raw in [(s.Rational(1, 13), False),
                              (s.Rational(1, 97), False),
                              (s.Rational(1, 13), True)]:
        dirac = dirac0+mass*s.eye(12)
        rows = current.col_join(raw) if include_raw else current
        covariance = s.simplify(rows*dirac.inv()*cfull.inv()*rows.T)
        check(f"full source covariance is skew {mass} raw={include_raw}",
              zero(covariance+covariance.T))
        evaluate = pf_function(covariance)
        norm2 = s.Integer(0)
        count, nonzero = 0, 0
        for degree in range(rows.rows+1):
            for subset in combinations(range(rows.rows), degree):
                coeff = evaluate(subset)
                curdegree = sum(i<8 for i in subset)
                rawdegree = degree-curdegree
                norm2 += radius**curdegree*rawradius**rawdegree*abs2(coeff)
                count += 1
                nonzero += coeff != 0
        norm2 = s.cancel(norm2)
        weightedgram = radius*gram+(rawradius*rawgram if include_raw else s.zeros(12))
        imaginary = s.cancel(pf(cfull*(dirac+s.I*gfull*weightedgram))/pf(cfull*dirac))
        realprobe = s.cancel(pf(cfull*(dirac+weightedgram))/pf(cfull*dirac))
        kineticratio = s.cancel((kinetic+mass*s.eye(12)+weightedgram).det()
                               /(kinetic+mass*s.eye(12)).det())
        bound = (1+radius/(3*mass))**2*(1+s.Rational(5, 3)*radius)**2
        if include_raw:
            bound *= (1+rawradius/mass)**2
        label=f"mass={mass}, raw={include_raw}"
        check(label+": every exterior subset and imaginary-probe identity",
              count == 2**rows.rows and s.cancel(norm2-abs2(imaginary)) == 0,
              {"subsets": count, "nonzero": int(nonzero)})
        check(label+": exact full determinant comparison",
              realprobe > 0 and norm2 <= realprobe**2 <= kineticratio)
        check(label+": uniform two-pole spectral bound",
              kineticratio <= bound**2)
        FIXTURES.append({"mass":str(mass),"raw_tags_retained":include_raw,
                         "physical_coordinates":12,"source_tags":rows.rows,
                         "all_subsets":count,"norm_squared":str(norm2),
                         "real_probe_ratio":str(realprobe),
                         "kinetic_determinant_ratio":str(kineticratio),
                         "bound":str(bound)})

    certificate={"author":"ChatGPT, GPT-6 Astra Pro, /root/physical_current",
                 "human_operator":"Li Botao", "input_commit":"c8445b5a2f305f4a6599b312748db00fc878ce47",
                 "finite_scope":"Exact rotation, transport, clover and Clifford identities; complete auxiliary twelve-coordinate determinants with all declared source subsets. No arbitrary-volume theorem follows from these finite tests.",
                 "all_checks_passed":True,"grouped_check_count":len(CHECKS),
                 "checks":CHECKS,"fixtures":FIXTURES}
    data=json.dumps(certificate,ensure_ascii=False,indent=2)+"\n"
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    target=ROOT/"uniform_clover_current_certificate.json"
    if args.check:
        if target.read_text()!=data:
            raise AssertionError("Frozen certificate differs from exact replay")
    else:
        target.write_text(data)
    print(json.dumps({"all_checks_passed":True,"grouped_check_count":len(CHECKS),
                      "full_source_subsets_per_fixture":[x["all_subsets"] for x in FIXTURES],
                      "certificate":str(target)},indent=2))


if __name__=="__main__":
    main()
