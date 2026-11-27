#!/usr/bin/env python3
"""Exact scalar and full-source finite checks; not a physical simulation."""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sympy as s

ROOT = Path(__file__).resolve().parent
CHECKS = []


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    CHECKS.append(name)


def ratio_text(value):
    return str(value.numerator) + "/" + str(value.denominator)


def source_pins():
    rows = json.loads((ROOT / "source_registry.json").read_text())
    for row in rows:
        data = (ROOT / row["file"]).read_bytes()
        check("source bytes: " + row["file"], len(data) == row["bytes"])
        check("source SHA256: " + row["file"],
              hashlib.sha256(data).hexdigest() == row["sha256"])
        check("source Git blob: " + row["file"],
              hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
              == row["git_blob"])


def chebyshev():
    y = s.Symbol("y")
    for r in range(2, 33):
        polynomial = s.Poly(s.chebyshevt(r, 1 + y), y)
        exact = 1 + r * r * y
        for j in range(2, r + 1):
            coefficient = s.Rational(2**j * r*r, s.factorial(2*j))
            for h in range(1, j):
                coefficient *= r*r - h*h
            exact += coefficient * y**j
        check("complete Chebyshev coefficient identity r=" + str(r),
              s.Poly(exact, y) == polynomial)
        residual = s.Poly(2*(polynomial.as_expr()-1)-r*r*(2*y+y*y), y)
        check("all residual coefficients nonnegative r=" + str(r),
              all(coefficient >= 0 for coefficient in residual.all_coeffs()))
    check("r=2 exact equality",
          s.expand(2*(s.chebyshevt(2,1+y)-1)-4*(2*y+y*y)) == 0)
    # e^v = 2 gives sinh(v)^2 = 9/16 and 2(cosh(v)-1) = 1/2.
    check("r=1 negative control", Q(9,16) > Q(1,2))
    return {"checked_degrees": [2,32], "arbitrary_degree_proof": "equations (10)-(11)"}


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def negate(matrix):
    return [[-x for x in row] for row in matrix]


def binary_weighted_sum(terms):
    """Sum coefficient * 2^-exponent with one final exact denominator."""
    if not terms:
        return Q(0)
    largest = max(terms)
    total = sum(coefficient * (1 << (largest-exponent))
                for exponent, coefficient in terms.items())
    return Q(total, 1 << largest)


def full_fock_fixture():
    modes = 6
    dimension = 1 << modes
    parity = [i.bit_count() % 2 for i in range(dimension)]
    # All 64 states and all possible odd transitions occur in every source.
    def seed(a, b, mod, sign=False):
        return [[0 if parity[i] == parity[j] else
                 (1+(a*i+b*j)%mod) * (-1 if sign and (i+j)%3 == 0 else 1)
                 for j in range(dimension)] for i in range(dimension)]
    m0, m1 = seed(17,13,11), seed(13,19,7)
    n0, n1 = seed(11,23,13,True), seed(29,7,17,True)
    chi = [m0,m1,negate(transpose(m1)),transpose(m0)]
    supercurrent = [n0,n1,transpose(n1),negate(transpose(n0))]
    gamma0 = [1,1,-1,-1]
    # The complete original -C gamma_0 maps 0->3, 1->-2, 2->-1, 3->0.
    reflection = [(3,1),(2,-1),(1,-1),(0,1)]
    check("full four-spinor current coherent adjoint",
          all(chi[a][j][i] == sign*chi[b][i][j]
              for a,(b,sign) in enumerate(reflection)
              for i in range(dimension) for j in range(dimension)))
    check("full four-spinor supercurrent coherent adjoint",
          all(supercurrent[a][j][i] == -sign*supercurrent[b][i][j]
              for a,(b,sign) in enumerate(reflection)
              for i in range(dimension) for j in range(dimension)))
    check("all original fixture states participate",
          all(any(chi[a][i][j] and supercurrent[a][i][j]
                  for a in range(4) for j in range(dimension))
              for i in range(dimension)))
    check("full odd parity retained",
          all((chi[a][i][j] == 0) == (parity[i] == parity[j])
              and (supercurrent[a][i][j] == 0) == (parity[i] == parity[j])
              for a in range(4) for i in range(dimension) for j in range(dimension)))

    def two_step(source, N, u, gamma=False):
        terms = defaultdict(int)
        for i in range(dimension):
            for j in range(dimension):
                coefficient = sum((gamma0[a] if gamma else 1)*source[a][i][j]**2
                                  for a in range(4))
                terms[j*(N-u-2)+i*(u-2)] += coefficient
        return binary_weighted_sum(terms)

    def four_step(N,t):
        divergence_terms = defaultdict(int)
        mixed_terms = defaultdict(int)
        mixed_gamma_terms = defaultdict(int)
        p,q = N-t-4,t-4
        for i in range(dimension):
            for j in range(dimension):
                coefficient = sum(supercurrent[a][i][j]**2 for a in range(4))
                # Direct squared matrix element of (T^2 S-S T^2)/2.
                divergence_terms[j*p+i*(q+4)] += coefficient
                divergence_terms[j*(p+2)+i*(q+2)] -= 2*coefficient
                divergence_terms[j*(p+4)+i*q] += coefficient
                for gamma,terms in ((False,mixed_terms),(True,mixed_gamma_terms)):
                    coefficient = sum((gamma0[a] if gamma else 1)
                                      *chi[a][i][j]*supercurrent[a][i][j]
                                      for a in range(4))
                    terms[j*(p+1)+i*(q+3)] += coefficient
                    terms[j*(p+3)+i*(q+1)] -= coefficient
        return (binary_weighted_sum(divergence_terms)/4,
                binary_weighted_sum(mixed_terms)/2,
                binary_weighted_sum(mixed_gamma_terms)/2)

    receipts = []
    for N in (18,21,24,27):
        t,r = N//3,N//6
        F = {u:two_step(supercurrent,N,u)
             for u in set((t-r,t-2,t,t+2,t+r,N-t))}
        norm,s2,s1 = four_step(N,t)
        c2,c1 = two_step(chi,N,t),two_step(chi,N,t,True)
        long_difference = F[t-r]-2*F[t]+F[t+r]
        check("exact centered source trace N="+str(N),
              norm == (F[t-2]-2*F[t]+F[t+2])/4)
        check("both thermal orientations N="+str(N), F[t] == F[N-t])
        check("full interacting-style smoothing algebra N="+str(N),
              0 <= norm <= long_difference/(r*r))
        check("complete thermal monotonicity N="+str(N),
              F[t+r] <= F[t] <= F[t-r])
        check("long difference upper bound N="+str(N),
              0 <= long_difference <= F[t-r]-F[t] <= F[t-r])
        check("complete mixed Gram determinant N="+str(N),
              (c1*s2-c2*s1)**2 <= (c2*c2-c1*c1)*(c2*norm-s2*s2))
        check("subtracted smoothed Gram bound N="+str(N),
              0 <= c2*norm-s2*s2 <= c2*long_difference/(r*r)-s2*s2)
        check("full source determinant bound N="+str(N),
              (c1*s2-c2*s1)**2 <=
              (c2*c2-c1*c1)*(c2*long_difference/(r*r)-s2*s2))
        # Two nonzero parameter-dependent scalar shifts; their cancellation is exact.
        for mass in (Q(-1,2592),Q(1,2592)):
            b2,b1 = -s2-mass*c2,-s1-mass*c1
            defect_norm = norm+2*mass*s2+mass*mass*c2
            check("complete scalar-mass cancellation N="+str(N)+" m="+str(mass),
                  c2*defect_norm-b2*b2 == c2*norm-s2*s2
                  and c1*b2-c2*b1 == -c1*s2+c2*s1)
        receipts.append({"N":N,"t":t,"long_step":r,
                         "source_states":dimension,
                         "nonzero_entries_per_source":4*(dimension*dimension//2),
                         "complete_trace_checks":10})

    check("all-period domain and constant finite arithmetic check",
          all(N//6>=3 and N//3-N//6>=3 and 2*(N//3+N//6)<=N
              and 7*(N//6)>=N and (N%6 != 0 or 6*(N//6)==N)
              for N in range(18,3001,3)))
    # Same-time replacement is false even with both thermal orientations.
    N,t=18,6
    both_images = Q(1,2)**(t-2)+Q(1,2)**(N-t-2)
    exact_divergence = Q(9,16)*both_images
    check("same-time replacement negative control",
          exact_divergence > Q(49,N*N)*both_images)
    check("backward thermal image negative control",
          Q(1,2)**(t-2) != Q(1,2)**(N-t-2))
    # exp(3/4)>1+3/4+(3/4)^2/2=65/32>2, hence log(2)<3/4.
    check("continuum energy replacement negative control",
          Q(1)+Q(3,4)+Q(9,32)==Q(65,32) and Q(65,32)>2)
    return {"canonical_complex_modes":modes,"complete_states":dimension,
            "full_spinor_entries":4,"periods":receipts,
            "same_time_divergence_ratio":"9/16",
            "all_period_finite_range":[18,3000,3]}


def ordered_response():
    T=s.diag(1,s.Rational(1,4))
    mark=s.Matrix([[s.Rational(1,2),s.Rational(1,4)],
                   [s.Rational(1,4),s.Rational(1,8)]])
    A=s.Matrix([[0,1],[1,-1024]])
    check("response mark positive",mark.det()==0 and mark.trace()>0)
    check("response mark at most transfer",(T-mark).det()==0 and (T-mark).trace()>0)
    def derivative_power(base,direction,n):
        return sum((base**j*direction*base**(n-1-j) for j in range(n)),s.zeros(base.rows))
    f=s.trace(T**10*A*T**4*A)
    df=s.trace(derivative_power(T,mark,10)*A*T**4*A
               +T**10*A*derivative_power(T,mark,4)*A)
    check("exact complete marked response value",
          f==s.Rational(8193,1048576) and df==-s.Rational(2739529,1048576))
    check("relative response negative control",abs(df)>14*f)
    fullT=s.diag(T,T);fullmark=s.diag(mark,mark)
    fullA=s.BlockMatrix([[s.zeros(2),A],[A,s.zeros(2)]]).as_explicit()
    parity=s.diag(1,1,-1,-1)
    fullf=s.trace(fullT**10*fullA*fullT**4*fullA)
    fulldf=s.trace(derivative_power(fullT,fullmark,10)*fullA*fullT**4*fullA
                  +fullT**10*fullA*derivative_power(fullT,fullmark,4)*fullA)
    check("complete parity-graded source",parity*fullA+fullA*parity==s.zeros(4))
    check("all four-state response terms retained",fullf==2*f and fulldf==2*df)
    return {"two_state_trace":str(f),"two_state_derivative":str(df),
            "complete_graded_states":4,"graded_trace":str(fullf),
            "graded_derivative":str(fulldf),
            "scope":"Auxiliary noncommuting-product obstruction, not a Wilson counterexample."}


def run():
    source_pins()
    result={"schema_version":1,
            "scientific_parent":"74550a0e38db543b07de0ee34fc4efd85aec0222",
            "human_operator":"Li Botao",
            "author":"ChatGPT, GPT-6 Astra Pro, /root/b08_force_signal",
            "analytic_scope":"Complete interacting long-time estimate (2)-(4); no gap assumption.",
            "b08_status":"open","accepted_wilson_score":40,
            "chebyshev":chebyshev(),"full_fock":full_fock_fixture(),
            "response_negative_control":ordered_response()}
    result["named_assertions"]=len(CHECKS)
    result["assertion_names_sha256"]=hashlib.sha256("\n".join(CHECKS).encode()).hexdigest()
    result["counting_policy"]="One named assertion per declared identity/domain check; no entry/transition visit inflation. Certificate comparison is reported separately."
    return result


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    result=run()
    certificate=ROOT/"interacting_time_smoothing_certificate.json"
    if args.check:
        if json.loads(certificate.read_text())!=result:
            raise AssertionError("frozen certificate mismatch")
        print("PASS:",result["named_assertions"],"named exact assertions; frozen certificate matches.")
    else:
        certificate.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
        print("WROTE:",result["named_assertions"],"named exact assertions;",certificate.name)


if __name__=="__main__":
    main()
