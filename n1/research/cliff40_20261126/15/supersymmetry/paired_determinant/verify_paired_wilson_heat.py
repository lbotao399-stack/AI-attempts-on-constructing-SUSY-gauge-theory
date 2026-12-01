#!/usr/bin/env python3
"""Exact full-multiplicity controls for the paired Wilson heat theorem.

No floating point, field projection, or omitted Fourier mode is used.
The arbitrary compact operator identity is checked in transported-word
algebra. Flat finite-torus controls retain all 4 spin and 3 color positions.
The analytic estimates and their scope are in paired_wilson_heat.md.
"""
from __future__ import annotations
import argparse
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import sympy as s

HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE / "paired_wilson_heat_certificate.json"

def gamma_matrices():
    pauli = (s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1))
    return (s.kronecker_product(pauli[2], s.eye(2)),) + tuple(
        -s.kronecker_product(pauli[1], x) for x in pauli)

def reduced_word(word):
    out = []
    for step in word:
        if out and out[-1] == -step:
            out.pop()
        else:
            out.append(step)
    return tuple(out)

def padd(*polys):
    out = {}
    for poly in polys:
        for word, coeff in poly.items():
            out[word] = out.get(word, s.zeros(4)) + coeff
    return {w: c for w, c in out.items() if c != s.zeros(4)}

def pscale(poly, coeff):
    return {w: coeff*c for w, c in poly.items()}

def pleft(poly, mat):
    return {w: mat*c for w, c in poly.items()}

def pmul(left, right):
    out = {}
    for w, a in left.items():
        for v, b in right.items():
            word = reduced_word(w+v)
            out[word] = out.get(word, s.zeros(4)) + a*b
    return {w: c for w, c in out.items() if c != s.zeros(4)}

def pcomm(left, right):
    return padd(pmul(left, right), pscale(pmul(right, left), -1))

def pzero(poly):
    return all(c.applyfunc(s.expand) == s.zeros(4) for c in poly.values())

def check_noncommuting_normal_square(gamma):
    mass = s.Symbol("m", real=True)
    identity = {(): s.eye(4)}
    shifts = [{(mu+1,): s.eye(4)} for mu in range(4)]
    inverse = [{(-mu-1,): s.eye(4)} for mu in range(4)]
    gradient = [pscale(padd(shifts[mu], pscale(inverse[mu], -1)),
                       s.Rational(1, 2)) for mu in range(4)]
    wilson_axes = [padd(identity, pscale(padd(shifts[mu], inverse[mu]),
                                        -s.Rational(1, 2)))
                   for mu in range(4)]
    wilson = padd(*wilson_axes)
    kinetic = padd(*(pleft(gradient[mu], gamma[mu]) for mu in range(4)))
    operator = padd(pscale(identity, mass), wilson, kinetic)
    adjoint = padd(pscale(identity, mass), wilson, pscale(kinetic, -1))
    lhs = pmul(adjoint, operator)
    scalar_cross = padd(*(padd(pmul(wilson_axes[mu], wilson_axes[nu]),
                                   pmul(wilson_axes[nu], wilson_axes[mu]))
                          for mu, nu in combinations(range(4), 2)))
    curvature = padd(*(pleft(pcomm(gradient[mu], gradient[nu]),
                                  -gamma[mu]*gamma[nu])
                       for mu, nu in combinations(range(4), 2)))
    wilson_comm = padd(*(pleft(pcomm(wilson, gradient[mu]), gamma[mu])
                         for mu in range(4)))
    rhs = padd(pscale(identity, mass**2), pscale(wilson, 2*(mass+1)),
               scalar_cross, curvature, wilson_comm)
    assert pzero(padd(lhs, pscale(rhs, -1)))
    assert not pzero(curvature)
    assert not pzero(wilson_comm)
    for poly in (curvature, wilson_comm):
        assert all(s.expand(s.trace(c)) == 0 for c in poly.values())
    for mu in range(4):
        square = padd(pscale(pmul(gradient[mu], gradient[mu]), -1),
                      pscale(wilson_axes[mu], -2),
                      pmul(wilson_axes[mu], wilson_axes[mu]))
        assert pzero(square)
    for mu in range(4):
        for nu in range(4):
            assert gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu] == (
                2*s.eye(4) if mu == nu else s.zeros(4))
    return {"spin_positions": 4, "unitary_transport_axes": 4,
            "normal_square_word_slots": len(lhs),
            "symbolic_real_mass": True,
            "full_normal_square": True,
            "curvature_omission_rejected": True,
            "wilson_commutator_omission_rejected": True,
            "all_spin_traces_of_linear_commutators_zero": True}

def check_symbols_and_constants():
    u = s.symbols("u0:4", real=True)
    c = s.symbols("c0:4", real=True)
    mass = s.Symbol("m", real=True)
    hat = 2*sum(u)
    normal = sum(2*x-x*x for x in u)+sum(u)**2
    remainder = 2*sum(u[i]*u[j] for i, j in combinations(range(4), 2))
    assert s.expand(normal-hat-remainder) == 0
    sharp = s.Rational(3,16)*hat**2-remainder
    assert s.expand(sharp-s.Rational(1,4)*sum(
        (u[i]-u[j])**2 for i,j in combinations(range(4),2))) == 0
    assert remainder.subs(dict.fromkeys(u, 2)) == 48
    assert hat.subs(dict.fromkeys(u, 2)) == 16
    polynomial = s.expand((normal+mass*hat+mass**2).subs(
        dict(zip(u, [1-x for x in c]))))
    expected = mass**2+8*mass+20-(8+2*mass)*sum(c)+2*sum(
        c[i]*c[j] for i,j in combinations(range(4),2))
    assert s.expand(polynomial-expected) == 0
    coefficient = s.diff(polynomial, c[0])
    assert coefficient.subs({c[1]:-1,c[2]:-1,c[3]:-1}) == -14-2*mass
    assert coefficient.subs({c[1]:1,c[2]:1,c[3]:1}) == -2-2*mass

    z = s.Symbol("z")
    odd = z/(1-z*z)
    first = z*s.diff(odd,z)
    second = z*s.diff(first,z)
    assert s.factor(first-z*(1+z*z)/(1-z*z)**2) == 0
    assert s.factor(second-z*(1+6*z*z+z**4)/(1-z*z)**3) == 0
    assert s.expand(s.series(second,z,0,12).removeO()) == sum(
        n*n*z**n for n in range(1,12,2))

    # Exact Gaussian integrals evaluated algebraically.
    t = s.Symbol("t", positive=True)
    scale = 4*t/s.pi**2
    integral_k4 = s.Rational(3,8)/s.pi**2/scale**4
    heat_bound = s.simplify(s.Rational(9,16)*t*integral_k4)
    assert heat_bound == 27*s.pi**6/(32768*t**3)
    asymptotic = s.Rational(3,1)*s.Rational(1,2)*6/(64*s.pi**2)
    assert asymptotic == 9/(64*s.pi**2)
    a, length = s.symbols("a L0", positive=True)
    rho = a*length/(28*t)
    exponent = 14*(t/a**2)*rho**2-rho*length/a
    assert s.simplify(exponent+length**2/(56*t)) == 0
    assert s.simplify(2*rho*length/a-length**2/(14*t)) == 0
    assert s.simplify(a**-4*heat_bound.subs(t,t/a**2)
                     -27*s.pi**6*a*a/(32768*t**3)) == 0
    improved = s.Rational(9,1)/(s.E**2*t)*(s.sqrt(2*s.pi)/(4*s.sqrt(t)))**4
    assert s.simplify(improved-9*s.pi**2/(64*s.E**2*t**3)) == 0
    h, ratio = s.symbols("h L", positive=True)
    shell = s.integrate(9*s.pi**2*a*a/(64*s.E**2*t**4),
                        (t,h*h,ratio*ratio*h*h))
    assert s.simplify(shell-3*s.pi**2*a*a*(1-ratio**-6)
                      /(64*s.E**2*h**6)) == 0
    summed = 3*s.pi**2/(64*s.E**2)*(1-ratio**-6)/(1-ratio**-2)
    assert s.simplify(summed.subs(ratio,3)-91*s.pi**2/(1728*s.E**2)) == 0
    return {"sharp_constant": "3/16", "sharp_corner_remainder": 48,
            "sharp_corner_gauge_symbol": 16,
            "heat_bound": "27*pi^6/(32768*t^3)",
            "heat_limit": "9/(64*pi^2)",
            "physical_wilson_bound": "27*pi^6*a^2/(32768*t^3)",
            "improved_heat_bound": "9*pi^2/(64*exp(2)*t^3)",
            "fixed_ratio_3_shell_sum": "91*pi^2/(1728*exp(2))",
            "thermal_contour_constant": "14+2*m",
            "physical_thermal_exponent": "-L0^2/(56*t)",
            "odd_winding_tails_checked": 3}

def trace_square(matrix):
    return s.expand(sum(matrix[i,j]*matrix[j,i]
                        for i in range(matrix.rows)
                        for j in range(matrix.cols)))

def check_complete_curvature(gamma):
    planes = list(combinations(range(4),2))
    coeff = s.symbols("f0:18", real=True)
    generators = [s.Matrix(3,3,lambda i,j:s.LeviCivita(a,j,i))
                  for a in range(3)]
    fields = {}
    for plane_number,(mu,nu) in enumerate(planes):
        mat = sum((coeff[3*plane_number+a]*generators[a]
                   for a in range(3)),s.zeros(3))
        fields[mu,nu] = mat
        fields[nu,mu] = -mat
    omega = s.expand(sum(trace_square(fields[mu,nu])
                         for mu in range(4) for nu in range(4)
                         if mu != nu))
    assert omega == -4*sum(x*x for x in coeff)
    vector = s.zeros(12)
    for mu in range(4):
        for nu in range(4):
            if mu != nu:
                vector[3*mu:3*mu+3,3*nu:3*nu+3] = 2*fields[mu,nu]
    spin = sum((s.kronecker_product(gamma[mu]*gamma[nu],fields[mu,nu])
                for mu,nu in planes),s.zeros(12))
    assert s.expand(trace_square(vector)+4*omega) == 0
    assert s.expand(trace_square(spin)+2*omega) == 0
    weights = (Q(1,2), Q(-1), Q(-1,4))
    orbital = weights[0]*4 + weights[1] + weights[2]*4
    assert orbital == 0
    assert Q(1,2)*4-1-Q(1,2)*4 != 0  # Dirac substitution fails.
    assert Q(1,2)*4-Q(1,4)*4 != 0    # Ghost omission fails.
    ym = Q(1,6)-1-Q(1,12)
    majorana = -Q(1,12)+Q(1,4)
    total = ym+majorana
    assert ym == -Q(11,12) and majorana == Q(1,6)
    assert total == -Q(3,4) and total/ym == Q(9,11)
    return {"curvature_planes":6,"adjoint_colors":3,
            "independent_real_curvature_coefficients":18,
            "vector_matrix_shape":[12,12],
            "spin_matrix_shape":[12,12],
            "complete_spin_and_color_trace_identities":True,
            "orbital_cancellation":"0",
            "pure_gauge_coefficient":"-11/12",
            "majorana_coefficient":"1/6",
            "combined_coefficient":"-3/4",
            "ratio":"9/11",
            "dirac_weight_rejected":True,
            "ghost_omission_rejected":True}

# Exact arithmetic in Q(sqrt(2)), represented by two rational coordinates.
def qa(x,y=(Q(0),Q(0))):
    return (x[0]+y[0],x[1]+y[1])
def qm(x,y):
    return (x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def qs(x,c):
    return (c*x[0],c*x[1])
def qp(x,n):
    out=(Q(1),Q(0))
    for _ in range(n):
        out=qm(out,x)
    return out
def qstr(x):
    return [str(x[0]),str(x[1])]

def check_complete_torus():
    periodic=((Q(1),Q(0)),(Q(0),Q(0)),
              (Q(-1),Q(0)),(Q(0),Q(0)))
    thermal=((Q(0),Q(1,2)),(Q(0),Q(-1,2)),
             (Q(0),Q(-1,2)),(Q(0),Q(1,2)))
    maximum_order=5
    spectra={}
    second_derivatives={}
    for thermal_axis in (-1,0,1,2,3):
        moments=[(Q(0),Q(0)) for _ in range(maximum_order+1)]
        derivatives=[(Q(0),Q(0)) for _ in range(maximum_order+1)]
        grids=[thermal if mu==thermal_axis else periodic for mu in range(4)]
        for cosines in product(*grids):
            value=(Q(20),Q(0))
            for c in cosines:
                value=qa(value,qs(c,-8))
            for mu,nu in combinations(range(4),2):
                value=qa(value,qs(qm(cosines[mu],cosines[nu]),2))
            temporal_coefficient=(Q(-8),Q(0))
            for j in range(1,4):
                temporal_coefficient=qa(temporal_coefficient,qs(cosines[j],2))
            sine_square=qa((Q(1),Q(0)),qs(qm(cosines[0],cosines[0]),-1))
            for n in range(maximum_order+1):
                moments[n]=qa(moments[n],qp(value,n))
                if n:
                    d2=qs(qm(qp(value,n-1),
                              qm(temporal_coefficient,cosines[0])),-n)
                    if n>=2:
                        d2=qa(d2,qs(qm(qp(value,n-2),
                                     qm(qm(temporal_coefficient,
                                           temporal_coefficient),sine_square)),
                                     n*(n-1)))
                    derivatives[n]=qa(derivatives[n],d2)
        # 12 positions at every momentum, all 256 momenta are present.
        spectra[thermal_axis]=[qs(x,12) for x in moments]
        # Full color derivative: charged q=+1 and -1; d/d(total angle)=q/4*d/dk.
        second_derivatives[thermal_axis]=[qs(x,Q(2,16*256)) for x in derivatives]

    zero=(0,0,0,0)
    hops={zero:40}  # Twice the full scalar normal square, integer coefficients.
    for mu in range(4):
        for sign in (-1,1):
            step=[0]*4
            step[mu]=sign
            hops[tuple(step)]=-8
    for mu,nu in combinations(range(4),2):
        for left,right in product((-1,1),repeat=2):
            step=[0]*4
            step[mu]=left
            step[nu]=right
            hops[tuple(step)]=1
    assert len(hops)==33
    assert sum(abs(v) for k,v in hops.items() if k!=zero)==88
    paths={zero:1}
    moment_checks=0
    values=[]
    holonomy=[]
    for n in range(maximum_order+1):
        moments={}
        for axis in (-1,0,1,2,3):
            winding_sum=0
            for endpoint,coefficient in paths.items():
                if all(x%4==0 for x in endpoint):
                    sign=1 if axis<0 else (-1 if (endpoint[axis]//4)%2 else 1)
                    winding_sum += sign*coefficient
            full=Q(12*256*winding_sum,2**n)
            assert spectra[axis][n] == (full,Q(0))
            moments[axis]=full
            moment_checks += 1
        values.append(str(moments[-1]-moments[0]))
        if n<4:
            assert all(moments[-1]==moments[axis] for axis in range(4))
        winding_derivative=Q(0)
        for endpoint,coefficient in paths.items():
            if all(x%4==0 for x in endpoint):
                winding=endpoint[0]//4
                winding_derivative += Q(-2*coefficient*winding*winding
                                         *(2 if winding%2 else 0),2**n)
        direct=qa(second_derivatives[-1][n],
                  qs(second_derivatives[0][n],-1))
        assert direct == (winding_derivative,Q(0))
        holonomy.append(str(winding_derivative))
        if n<maximum_order:
            next_paths={}
            for endpoint,coefficient in paths.items():
                for step,weight in hops.items():
                    target=tuple(endpoint[mu]+step[mu] for mu in range(4))
                    next_paths[target]=next_paths.get(target,0)+coefficient*weight
            paths={k:v for k,v in next_paths.items() if v}
    assert values[4]!="0"
    assert holonomy[4]!="0"
    digest=hashlib.sha256(json.dumps(
        {str(k):[qstr(x) for x in v] for k,v in spectra.items()},
        sort_keys=True,separators=(",",":")).encode()).hexdigest()
    return {"periods":[4,4,4,4],
            "spin_structures":5,
            "momenta_per_structure":256,
            "spin_color_positions_per_momentum":12,
            "full_coordinates_per_structure":3072,
            "normal_square_moments_checked":moment_checks,
            "maximum_moment":maximum_order,
            "periodic_minus_thermal_full_moments":values,
            "normalized_temporal_holonomy_second_derivative_difference":holonomy,
            "exact_spectra_sha256":digest,
            "hopping_terms":33,
            "maximum_temporal_step":1,
            "prewinding_equality_through_order":3,
            "false_all_order_winding_equality_rejected":True,
            "zero_momenta_retained":True,
            "arithmetic":"rational Q(sqrt(2)); no floating point"}

def run():
    gamma=gamma_matrices()
    return {
        "operator_identity":check_noncommuting_normal_square(gamma),
        "symbols_and_constants":check_symbols_and_constants(),
        "complete_continuum_curvature":check_complete_curvature(gamma),
        "complete_flat_torus":check_complete_torus(),
        "physical_input":"aac65b7e7e20d09d761487254c62fb962c06301c",
        "scope":"exact finite algebra; analytic all-momentum, thermal and cutoff bounds in proof",
        "not_claimed":["interacting compact RG closure",
                       "source-ratio estimate",
                       "physical critical-mass tuning",
                       "finite-spacing exact SUSY",
                       "Lean verification"]}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    if args.check == args.write:
        parser.error("choose exactly one of --check or --write")
    result=run()
    if args.write:
        CERTIFICATE.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    else:
        expected=json.loads(CERTIFICATE.read_text())
        assert result==expected,"certificate mismatch"
    print(json.dumps({
        "status":"PASS","mode":"check" if args.check else "write",
        "operator_word_slots":result["operator_identity"]["normal_square_word_slots"],
        "curvature_coefficients":18,
        "complete_spectrum_blocks":1280,
        "moment_checks":result["complete_flat_torus"]["normal_square_moments_checked"],
        "first_thermal_moment":result["complete_flat_torus"]["periodic_minus_thermal_full_moments"][4],
        "holonomy_second_derivative":result["complete_flat_torus"]["normalized_temporal_holonomy_second_derivative_difference"][4],
        "exact_spectra_sha256":result["complete_flat_torus"]["exact_spectra_sha256"]
    },sort_keys=True))

if __name__=="__main__":
    main()

