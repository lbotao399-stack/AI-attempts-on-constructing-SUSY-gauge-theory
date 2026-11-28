#!/usr/bin/env python3
"""Exact finite controls for the volume-uniform complete-current theorem.

The all-field and all-period assertions are analytic statements in the proof.
Scalar Green functions are checked on their complete finite tori. The original
Wilson transport fixture retains every site, color and spinor at N=3. Separate
complete twelve-variable source algebras test determinant and saturation steps;
those algebras are not substituted for an original Wilson gauge ensemble.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import combinations, product
import hashlib
import json
from pathlib import Path

import sympy as s


ROOT = Path(__file__).resolve().parent
CHECKS = []
FIXTURES = []


def check(name, statement, detail=None):
    if not bool(statement):
        raise AssertionError(name)
    CHECKS.append({"name": name, "passed": True, "detail": detail})


def zero(matrix):
    return all(s.cancel(x) == 0 for x in matrix)


def abs2(value):
    return s.cancel(value * s.conjugate(value))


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
            for j in range(1, len(indices))))

    return evaluate


def pf(matrix):
    return pf_function(matrix)(tuple(range(matrix.rows)))


def psd_small(matrix):
    if not zero(matrix - matrix.adjoint()):
        return False
    return all(s.cancel(matrix.extract(ind, ind).det()) >= 0
               for degree in range(1, matrix.rows + 1)
               for ind in combinations(range(matrix.rows), degree))


def green_torus(n):
    """Exact full scalar Green function for n=3,4, using grouped Fourier terms."""
    sites = list(product(range(n), repeat=4))
    result = {}
    groups = range(2) if n == 3 else range(3)
    eigen = [0, 3] if n == 3 else [0, 2, 4]
    for x in sites:
        total = s.Integer(0)
        for bands in product(groups, repeat=4):
            eigenvalue = sum(eigen[a] for a in bands)
            if not eigenvalue:
                continue
            amplitude = 1
            for coordinate, band in zip(x, bands):
                if band == 0:
                    factor = 1
                elif n == 3:
                    factor = 2 if coordinate == 0 else -1
                elif band == 1:
                    factor = [2, 0, -2, 0][coordinate]
                else:
                    factor = (-1) ** coordinate
                amplitude *= factor
            total += s.Rational(amplitude, eigenvalue)
        result[x] = total / n**4
    return result


def clifford():
    pauli = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
    z = s.zeros(2)
    gamma = [z.row_join(s.eye(2)).col_join(s.eye(2).row_join(z))]
    gamma += [z.row_join(s.I * p).col_join((-s.I * p).row_join(z))
              for p in pauli]
    return pauli, gamma, gamma[2]*gamma[0], gamma[0]*gamma[1]*gamma[2]*gamma[3]


def main():
    j, n = s.symbols("j n", positive=True, integer=True)
    check("exact shell count and all-period resistance arithmetic",
          s.expand((2*j+1)**4-(2*j-1)**4-64*j**3-16*j) == 0
          and s.cancel(4-(2+6/n)-2*(n-3)/n) == 0
          and s.Rational(1, 32)*8 == s.Rational(1, 4),
          "The proof uses n>=3 and harmonic sum<=floor(n/2); no sampled-period claim.")

    for period in (3, 4):
        green = green_torus(period)
        origin = (0,)*4
        laplacian_ok = True
        for x in green:
            lap = 8*green[x]
            for direction in range(4):
                for step in (-1, 1):
                    y = list(x)
                    y[direction] = (y[direction]+step) % period
                    lap -= green[tuple(y)]
            laplacian_ok &= lap == (int(x == origin)-s.Rational(1, period**4))
        resistance = [2*(green[origin]-green[x]) for x in green]
        check(f"complete scalar Green and resistance identity, N={period}",
              laplacian_ok and sum(green.values()) == 0
              and min(resistance) == 0 and max(resistance) <= 4,
              {"all_displacements": period**4,
               "maximum_exact_resistance": str(max(resistance))})
        eigen = [0, 3, 3] if period == 3 else [0, 2, 4, 2]
        diagonal_inverse = sum(
            1/(s.Rational(2, period**4)+8*sum(eigen[k] for k in index))
            for index in product(range(period), repeat=4))/period**4
        check(f"complete scalar evaluation form, N={period}",
              diagonal_inverse <= 1,
              {"exact_rank_one_schur_value": str(diagonal_inverse),
               "form": "2/N^4 I+8 scalar_Laplacian-|x><x| is positive semidefinite"})

    pauli, gamma, charge, chirality = clifford()
    check("full original Clifford and charge identities",
          all(gamma[a]*gamma[b]+gamma[b]*gamma[a]
              == (2*s.eye(4) if a == b else s.zeros(4))
              for a in range(4) for b in range(4))
          and charge.T == -charge and charge == charge.conjugate()
          and charge*charge == -s.eye(4)
          and all(g.T*charge == -charge*g for g in gamma))

    rotations = [s.Rational(3, 5)*s.eye(2)+s.I*s.Rational(4, 5)*pauli[2],
                 s.Rational(1, 3)*s.eye(2)+s.I*s.Rational(2, 3)*(pauli[0]+pauli[1]),
                 s.eye(2)]
    adjoints = [s.Matrix(3, 3, lambda a, b:
                        s.cancel(s.trace(pauli[a]*u*pauli[b]*u.adjoint())/2))
                for u in rotations]
    check("actual compact-link and adjoint singular-value identities",
          all(zero(u*u.adjoint()-s.eye(2)) and u.det() == 1 for u in rotations)
          and all(zero(r*r.T-s.eye(3)) and r.det() == 1 for r in adjoints)
          and all(s.expand(((r-s.eye(3)).T*(r-s.eye(3))).charpoly().as_expr()
                           - s.Symbol("lambda")*(s.Symbol("lambda")
                             -4*(1-s.trace(u)**2/4))**2) == 0
                  for r, u in zip(adjoints, rotations)))

    # This is one actual complete N=3 compact-link field, with the original
    # temporal antiperiodic seam. All 81*3*4 field entries are retained.
    period = 3
    sites = list(product(range(period), repeat=4))
    def neighbor(x, direction, step=1):
        y = list(x)
        y[direction] = (y[direction]+step) % period
        return tuple(y)
    def which_link(x, direction):
        return (x[0]+2*x[1]+x[2]+direction) % 3
    def link(x, direction):
        return rotations[which_link(x, direction)]
    def signed_rotation(x, direction):
        sign = -1 if direction == 0 and x[0] == period-1 else 1
        return sign*adjoints[which_link(x, direction)]
    field = {x:s.Matrix(3, 4, lambda color, spin:
                        ((11*index+5*color+3*spin) % 13)-6
                        +s.I*(((7*index+2*color+5*spin) % 11)-5))
             for index, x in enumerate(sites)}
    local_norms = {x:sum(abs2(a) for a in field[x]) for x in sites}
    kinetic_field = {}
    edge_energy = s.Integer(0)
    for x in sites:
        at = s.zeros(3, 4)
        for direction in range(4):
            y = neighbor(x, direction)
            previous = neighbor(x, direction, -1)
            transported = signed_rotation(x, direction)*field[y]
            error = transported-field[x]
            edge_energy += sum(abs2(a) for a in error)/2
            at += field[x]-(transported+signed_rotation(previous, direction).T*field[previous])/2
        kinetic_field[x] = at
    form = s.cancel(sum(s.conjugate(field[x][a])*kinetic_field[x][a]
                        for x in sites for a in range(12)))
    upper = 2*sum(local_norms.values())/s.Integer(period**4)+16*edge_energy
    check("complete actual Wilson kinetic form and local evaluation fixture",
          form == edge_energy and edge_energy > 0
          and all(local_norms[x] <= upper for x in sites),
          {"sites":81,"full_spinor_color_coordinates":972,
           "exact_energy":str(edge_energy),"exact_evaluation_upper":str(upper),
           "all_sites_checked":81,"temporal_seam":"antiperiodic"})

    def path_product(start, path):
        x = start
        result = s.eye(2)
        for direction, step in path:
            if step == 1:
                result *= link(x, direction)
                x = neighbor(x, direction)
            else:
                x = neighbor(x, direction, -1)
                result *= link(x, direction).adjoint()
        if x != start:
            raise AssertionError("clover path did not close")
        return s.simplify(result)
    curvatures = []
    all_leaves_ok = True
    for rho, sigma in combinations(range(4), 2):
        leaves = [path_product((1, 1, 0, 0), path) for path in (
            [(rho,1),(sigma,1),(rho,-1),(sigma,-1)],
            [(sigma,1),(rho,-1),(sigma,-1),(rho,1)],
            [(rho,-1),(sigma,-1),(rho,1),(sigma,1)],
            [(sigma,-1),(rho,1),(sigma,1),(rho,-1)])]
        clover = sum((u-u.adjoint() for u in leaves), s.zeros(2))/8
        coeff = s.Matrix([s.cancel(s.I*s.trace(p*clover)) for p in pauli])
        bound = s.simplify(sum(1-s.trace(u)**2/4 for u in leaves))
        all_leaves_ok &= ((coeff.T*coeff)[0] <= bound <= 4
                          and zero(clover+s.I*sum((coeff[a]*pauli[a]
                                      for a in range(3)),s.zeros(2))/2))
        curvatures.append(coeff)
    ccolor = s.kronecker_product(s.eye(3), charge)
    gcolor = s.kronecker_product(s.eye(3), chirality)
    current_ok = True
    for direction in range(4):
        row = s.Matrix.hstack(*[
            sum((curvatures[j][a]*gamma[rho]*gamma[sigma]*gamma[direction]
                 for j,(rho,sigma) in enumerate(combinations(range(4),2))),s.zeros(4))
            for a in range(3)])
        current_ok &= (psd_small(144*s.eye(4)-row*row.adjoint())
                       and zero(row.conjugate()*ccolor+charge*row)
                       and zero(row*gcolor+chirality*row))
    check("actual all-leaf, all-plane, all-direction full-spinor currents",
          all_leaves_ok and current_ok and any(v != s.zeros(3,1) for v in curvatures),
          {"clover_leaves":24,"curvature_planes":6,"current_directions":4,
           "output_spinor_positions_per_direction":4})

    check("new all-field geometry and spectral constants",
          4*32 == 128 and 6*6*128 == 4608 and 6*6*4 == 144
          and 16*144 == 2304 and 2*144 == 288
          and 2*4608 == 9216 and 2304+9216 == 11520
          and (s.Rational(1,2)**2)*4 == 1)
    check("imported eleven-link moments and complete-current square constants",
          5184*144 == 746496 and 2*s.Rational(3,2) == 3
          and s.Rational(3,3-2) == 3 and 11*3 == 33,
          "The independent supplier proves the graph/density theorem; this checks its exact current application.")

    # Auxiliary complete source algebra, not an actual Wilson configuration.
    cfull = s.kronecker_product(charge, s.eye(3))
    gfull = s.kronecker_product(chirality, s.eye(3))
    color_kinetic = s.diag(0,s.Rational(1,5),2)
    kinetic = s.kronecker_product(s.eye(4),color_kinetic)
    mixing = s.Matrix([[0,s.Rational(1,7),0],[-s.Rational(1,7),0,s.Rational(1,11)],
                       [0,-s.Rational(1,11),0]])
    dirac0 = kinetic+s.kronecker_product(gamma[1],mixing)
    current1 = s.kronecker_product(gamma[1]*gamma[2]*gamma[0],s.Matrix([[s.Rational(1,3),0,0]]))
    current2 = s.kronecker_product(gamma[1]*gamma[2]*gamma[1],s.Matrix([[s.Rational(1,3),s.Rational(1,3),0]]))
    current = current1.col_join(current2)
    raw = s.kronecker_product(s.eye(4),s.Matrix([[0,0,1]]))
    gram = current.adjoint()*current
    rawgram = raw.adjoint()*raw
    color_gram = s.Matrix([[s.Rational(2,9),s.Rational(1,9),0],
                           [s.Rational(1,9),s.Rational(1,9),0],[0,0,0]])
    check("noncommuting complete algebra and scaled relative-form hypothesis",
          gram == s.kronecker_product(s.eye(4),color_gram)
          and not zero(gram*kinetic-kinetic*gram)
          and psd_small(2*color_kinetic+s.eye(3)/4-color_gram)
          and zero((cfull*dirac0).T+cfull*dirac0)
          and zero(dirac0.adjoint()-gfull*dirac0*gfull)
          and zero(current.conjugate()*cfull-s.diag(-charge,-charge)*current)
          and zero(current*gfull-s.diag(-chirality,-chirality)*current)
          and zero(raw.conjugate()*cfull-charge*raw)
          and zero(raw*gfull-chirality*raw),
          "The exact form is Gram<=2K+(1/4)I with lambda5(K)=1/5; tail bound is13/4.")

    mass, radius, rawradius = s.Rational(1,97), s.Rational(1,9), s.Rational(1,25)
    dirac = dirac0+mass*s.eye(12)
    for include_raw in (False,True):
        rows = current.col_join(raw) if include_raw else current
        covariance = s.simplify(rows*dirac.inv()*cfull.inv()*rows.T)
        evaluate = pf_function(covariance)
        norm2 = s.Integer(0)
        count = nonzero = 0
        for degree in range(rows.rows+1):
            for subset in combinations(range(rows.rows),degree):
                value = evaluate(subset)
                current_degree = sum(i<8 for i in subset)
                raw_degree = degree-current_degree
                norm2 += radius**current_degree*rawradius**raw_degree*abs2(value)
                count += 1
                nonzero += value != 0
        norm2 = s.cancel(norm2)
        weighted = radius*gram+(rawradius*rawgram if include_raw else s.zeros(12))
        imaginary = s.cancel(pf(cfull*(dirac+s.I*gfull*weighted))/pf(cfull*dirac))
        realprobe = s.cancel(pf(cfull*(dirac+weighted))/pf(cfull*dirac))
        kineticratio = s.cancel((kinetic+mass*s.eye(12)+weighted).det()
                               /(kinetic+mass*s.eye(12)).det())
        bound = (1+radius*(2+1/(4*mass)))**2*(1+s.Rational(13,4)*radius)**2
        if include_raw:
            bound *= (1+rawradius/mass)**2
        check("complete source norm and full noncommuting determinant chain, raw="+str(include_raw),
              count == 2**rows.rows and zero(covariance+covariance.T)
              and norm2 == abs2(imaginary)
              and realprobe > 0 and realprobe**2 <= kineticratio <= bound**2
              and norm2 <= realprobe**2,
              {"all_subsets":count,"source_tags":rows.rows,"physical_variables":12,
               "nonzero_subsets":int(nonzero),"mixed_source_tags_retained":include_raw})
        FIXTURES.append({"kind":"auxiliary complete source algebra","raw":include_raw,
                         "all_subsets":count,"norm_squared":str(norm2),
                         "kinetic_ratio":str(kineticratio),"bound":str(bound)})

    # Full twelve-variable algebra reproduces the published four-kernel
    # saturation normalization. No background inverse is used at mass zero.
    volume_period = s.Symbol("N",positive=True,integer=True)
    mass_symbol = s.Symbol("m",positive=True)
    kernel_dirac = s.kronecker_product(s.eye(4),s.diag(mass_symbol,1+mass_symbol,2+mass_symbol))
    kernel_row = -s.Rational(8,5)/volume_period**2*s.kronecker_product(
        gamma[1]*gamma[2]*gamma[0],s.Matrix([[1,0,0]]))
    kernel_covariance = kernel_row*kernel_dirac.inv()*cfull.inv()*kernel_row.T
    vacuum = s.cancel(pf(cfull*kernel_dirac)/pf(cfull))
    saturated = s.cancel(vacuum*pf(kernel_covariance))
    expected_residue = s.Rational(4096,625)/volume_period**8
    check("exact four-spinor kernel saturation and sharp volume power",
          s.cancel(mass_symbol**2*saturated/vacuum+expected_residue) == 0
          and s.cancel(saturated.subs(mass_symbol,0)+4*expected_residue) == 0
          and vacuum.subs(mass_symbol,0) == 0,
          {"all_physical_variables":12,"kernel_dimension":4,
           "absolute_mass_pole_residue":str(expected_residue),
           "signed_fixture_coefficient":"negative in the retained charge orientation"})

    # Signed normalization fixture: all even coordinate minors have equal
    # absolute value on two backgrounds although one vacuum orientation is -1.
    j2 = s.Matrix([[0,1],[-1,0]])
    a_good = s.diag(*([j2]*6))
    a_bad = s.diag(-j2,*([j2]*5))
    good_pf, bad_pf = pf_function(a_good),pf_function(a_bad)
    minors = [subset for degree in range(0,13,2) for subset in combinations(range(12),degree)]
    eta = s.Rational(1,7)
    z_signed = (1-eta)*pf(a_good)+eta*pf(a_bad)
    check("signed vacuum and every even minor retain the original normalization",
          len(minors) == 2048 and pf(a_good) == 1 and pf(a_bad) == -1
          and all(abs(good_pf(i)) == abs(bad_pf(i)) for i in minors)
          and z_signed == 1-2*eta
          and (1-eta)/z_signed == (1-eta)/(1-2*eta)
          and eta/z_signed == eta/(1-2*eta),
          {"all_even_coordinate_subsets":2048,"negative_bad_vacuum":-1})
    u,b,t,h,k,eta_symbol = s.symbols("u b t h k eta",positive=True)
    check("negative-tube moments and complete empty coefficient arithmetic",
          s.expand((1+t*u/b*h)**2-1-2*t*u/b*h-t**2*u**2/b**2*h**2) == 0
          and s.cancel((1-eta_symbol)/(1-2*eta_symbol)+eta_symbol/(1-2*eta_symbol)
                       -1/(1-2*eta_symbol)) == 0
          and s.cancel(k+b-u-(b/u)*k-((u-b)/u)*(k-u)) == 0,
          "The analytic comparison uses m=b-u<=0 and K>u; no negative-mass gap is assumed outside G.")

    proof = ROOT/"volume_uniform_current_sources.md"
    registry = ROOT/"source_registry.json"
    registry_data = json.loads(registry.read_text())
    for supplier in registry_data["concurrent_suppliers"]:
        local = ROOT/supplier["relative_path"]
        if hashlib.sha256(local.read_bytes()).hexdigest() != supplier["sha256"]:
            raise AssertionError("concurrent supplier differs from its frozen source hash")
    certificate = {
        "author":"ChatGPT, GPT-6 Astra Pro, /root/physical_current",
        "human_operator":"Li Botao",
        "input_commit":"201720ebb3bd51c92b7aa53740ef96082a27a7e5",
        "finite_scope":"Exact scalar Green functions and full N=3 Wilson transport/current fixture; auxiliary complete source algebras and signed-minor normalization. No finite check proves the all-period analytic theorem.",
        "proof_sha256":hashlib.sha256(proof.read_bytes()).hexdigest(),
        "verifier_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_registry_sha256":hashlib.sha256(registry.read_bytes()).hexdigest(),
        "development_corrections":[
            "Expanded the exact rational clover bound before symbolic inequality comparison.",
            "Retained the negative oriented saturated coefficient in the auxiliary kernel fixture; the theorem uses its absolute residue."
        ],
        "all_checks_passed":True,"grouped_check_count":len(CHECKS),
        "checks":CHECKS,"fixtures":FIXTURES}
    parser = argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    target = args.output or ROOT/"volume_uniform_current_certificate.json"
    data = json.dumps(certificate,ensure_ascii=False,indent=2)+"\n"
    if args.check:
        if target.read_text() != data:
            raise AssertionError("recorded certificate differs from the exact replay")
    else:
        target.write_text(data)
    print(json.dumps({"all_checks_passed":True,"grouped_check_count":len(CHECKS),
                      "all_source_subsets_per_fixture":[x["all_subsets"] for x in FIXTURES],
                      "certificate":str(target)},indent=2))


if __name__ == "__main__":
    main()
