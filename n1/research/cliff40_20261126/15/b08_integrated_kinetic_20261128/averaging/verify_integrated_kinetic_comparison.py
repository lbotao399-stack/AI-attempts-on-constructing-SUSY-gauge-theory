#!/usr/bin/env python3
"""Exact finite algebra for the integrated kinetic-comparison proofs.

Computation author: ChatGPT, GPT-6 Astra Pro, /root/physical_current.
Analytic proof author: /root, with the separately disclosed contributions
recorded in the proof. Human operator: Li Botao.

The finite matrices here are complete compatible auxiliary algebras, not
claims of original Wilson link configurations. The all-minor probability
theorem and arbitrary-cutoff conclusions require the written proofs.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
from itertools import combinations
import json
from math import comb, factorial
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
    return all(s.simplify(v) == 0 for v in matrix)


def frac(value):
    value = s.Rational(value)
    return Fraction(int(value.p), int(value.q))


def rational_pfaffian_function(matrix):
    entries = [[frac(v) for v in matrix.row(j)] for j in range(matrix.rows)]

    @lru_cache(None)
    def evaluate(indices):
        if not indices:
            return Fraction(1)
        if len(indices) % 2:
            return Fraction(0)
        return sum(((-1) ** (j + 1) * entries[indices[0]][indices[j]]
                    * evaluate(indices[1:j] + indices[j+1:])
                    for j in range(1, len(indices))), Fraction(0))

    return evaluate


def complex_pfaffian_function(matrix):
    matrix = s.ImmutableMatrix(matrix)

    @lru_cache(None)
    def evaluate(indices):
        if not indices:
            return s.Integer(1)
        if len(indices) % 2:
            return s.Integer(0)
        return s.cancel(sum(
            (-1) ** (j+1) * matrix[indices[0], indices[j]]
            * evaluate(indices[1:j] + indices[j+1:])
            for j in range(1, len(indices))))

    return evaluate


def pf(matrix):
    return complex_pfaffian_function(matrix)(tuple(range(matrix.rows)))


def abs2(value):
    return s.cancel(value*s.conjugate(value))


def sign_of_subset_first(subset):
    return (-1) ** sum(value-position for position, value in enumerate(subset))


def row_wedge_minors(rows, subset):
    """All nonzero minors of the selected ordered rows by exterior multiplication.

    Missing keys are exact zeros. The later Cauchy–Binet sum still visits
    every coordinate subset, including every such zero.
    """
    terms = {(): Fraction(1)}
    for row in subset:
        following = {}
        for present, coefficient in terms.items():
            for column in range(rows.cols):
                value = frac(rows[row,column])
                if value == 0 or column in present:
                    continue
                sign = (-1) ** sum(j > column for j in present)
                target = tuple(sorted(present+(column,)))
                following[target] = following.get(target,Fraction(0))+sign*coefficient*value
        terms = {key: value for key,value in following.items() if value}
    return terms


def complete_pfaffian_expansion():
    size = 12
    indices = tuple(range(size))
    pair = s.Matrix([[0, 1], [-1, 0]])
    original_pairs = s.diag(*(j*pair for j in range(1, 7)))
    change = s.eye(size)
    for i in range(size):
        for j in range(i+1, size):
            if (i+2*j) % 3 == 0:
                change[i, j] = s.Rational(1, 7)
    original = change*original_pairs*change.T
    vector = s.Matrix(range(1, size+1))
    orthogonal = s.eye(size)-2*vector*vector.T/(vector.T*vector)[0]
    correction = orthogonal*s.diag(*(s.Rational(j, 11)*pair for j in range(1, 5)),
                                   s.zeros(2), s.zeros(2))*orthogonal.T
    check("full twelve-coordinate original and rank-eight correction are skew",
          original.T == -original and correction.T == -correction
          and original.shape == correction.shape == (12, 12))
    check("complete invertible basis changes and exact correction rank",
          change.det() == 1 and orthogonal.T*orthogonal == s.eye(12)
          and correction.rank() == 8 and original.det() != 0)
    check("correction has nontrivial cross-coordinate couplings",
          any(correction[i,j] != 0 for i in range(8) for j in range(8,12))
          and original*correction != correction*original)
    eval_original = rational_pfaffian_function(original)
    eval_correction = rational_pfaffian_function(correction)
    eval_inverse = rational_pfaffian_function(original.inv())
    eval_sum = rational_pfaffian_function(original+correction)
    vacuum = eval_original(indices)
    addition = Fraction(0)
    complementary_ok, norm_ok, frobenius_ok, rank_stop_ok = True, True, True, True
    counts = {degree: 0 for degree in range(0, 13, 2)}
    nonzero_correction = {degree: 0 for degree in range(0, 13, 2)}
    norm = Fraction(4, 11)
    frobenius2 = sum((frac(v)**2 for v in correction), Fraction(0))
    for degree in range(0, 13, 2):
        for subset in combinations(indices, degree):
            complement = tuple(j for j in indices if j not in subset)
            correction_pf = eval_correction(subset)
            original_complement = eval_original(complement)
            subset_sign = sign_of_subset_first(subset)
            addition += subset_sign*correction_pf*original_complement
            complementary_ok &= (
                original_complement == (-1)**(degree//2)*subset_sign
                *vacuum*eval_inverse(subset))
            norm_ok &= correction_pf**2 <= norm**degree
            frobenius_ok &= correction_pf**2 <= frobenius2**(degree//2)
            if degree > 8:
                rank_stop_ok &= correction_pf == 0
            counts[degree] += 1
            nonzero_correction[degree] += correction_pf != 0
    check("all 2048 even subsets of the full original dimension are present",
          sum(counts.values()) == 2048
          and all(counts[d] == comb(12,d) for d in counts), counts)
    check("complete signed Pfaffian addition identity",
          addition == eval_sum(indices),
          {"left_pfaffian":str(eval_sum(indices)),"sum":str(addition)})
    check("every complementary-minor inverse identity including both endpoints",
          complementary_ok,
          "The exact subset permutation sign and (-1)^j are included.")
    check("all 67 degree-ten and degree-twelve correction Pfaffians vanish",
          rank_stop_ok and counts[10]+counts[12] == 67
          and nonzero_correction[8] > 1, nonzero_correction)
    check("every correction Pfaffian obeys the sharp available operator norm bound",
          norm_ok and frobenius2 == Fraction(60,121),
          {"operator_norm":str(norm),"frobenius_norm_squared":str(frobenius2)})
    check("every correction Pfaffian obeys the requested full Frobenius norm bound",
          frobenius_ok,
          "|Pf(B_J)|^2 <= ||B||_F^(2j) is checked on every size-2j subset.")
    FIXTURES.append({"name":"complete_rank_eight_addition","physical_coordinates":12,
                     "even_coordinate_subsets":2048,"correction_rank":8,
                     "nonzero_correction_minors_by_size":nonzero_correction,
                     "original_pfaffian":str(vacuum),"sum_pfaffian":str(addition)})


def complete_source_fixtures():
    pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1)]
    z=s.zeros(2)
    gamma=[z.row_join(s.eye(2)).col_join(s.eye(2).row_join(z))]
    gamma += [z.row_join(s.I*p).col_join((-s.I*p).row_join(z)) for p in pauli]
    charge=gamma[2]*gamma[0]
    chirality=gamma[0]*gamma[1]*gamma[2]*gamma[3]
    cfull=s.kronecker_product(charge,s.eye(3))
    gfull=s.kronecker_product(chirality,s.eye(3))
    selected=tuple(3*spin+color for spin in range(4) for color in (0,1))
    color_vector=s.Matrix([1,2,2])
    color_basis=s.eye(3)-2*color_vector*color_vector.T/(color_vector.T*color_vector)[0]
    full_basis=s.kronecker_product(s.eye(4),color_basis)
    rows=s.eye(12).extract(selected,tuple(range(12)))*full_basis
    output_c=s.kronecker_product(charge,s.eye(2))
    output_g=s.kronecker_product(chirality,s.eye(2))
    gram=rows.T*rows
    check("complete source fixture Clifford charge and all-eight-output compatibility",
          all(gamma[a]*gamma[b]+gamma[b]*gamma[a]
              ==(2*s.eye(4) if a==b else s.zeros(4)) for a in range(4) for b in range(4))
          and charge.T == -charge and charge*charge == -s.eye(4)
          and zero(rows.conjugate()*cfull-output_c*rows)
          and zero(rows*gfull-output_g*rows)
          and rows.rank() == 8 and full_basis.T*full_basis==s.eye(12)
          and full_basis.det()==1)
    cases=[
        {"name":"negative_mass_rank_eight_correction","mass":-s.Rational(1,2),
         "kinetic_color":s.diag(s.Rational(1,8),s.Rational(1,4),2),
         "mixing":s.Matrix([[0,s.Rational(1,7),0],[-s.Rational(1,7),0,s.Rational(1,11)],
                             [0,-s.Rational(1,11),0]]),"radius":s.Rational(1,10)},
        {"name":"zero_mass_complete_kernel_saturation","mass":s.Integer(0),
         "kinetic_color":s.diag(0,1,2),
         "mixing":s.Matrix([[0,0,0],[0,0,s.Rational(1,7)],[0,-s.Rational(1,7),0]]),
         "radius":s.Rational(1,17)},
    ]
    cauchy_binet_results=[]
    for case in cases:
        name,mass,radius=case["name"],case["mass"],case["radius"]
        kinetic=s.kronecker_product(s.eye(4),case["kinetic_color"])
        anti=s.kronecker_product(gamma[1],case["mixing"])
        dirac=kinetic+anti+mass*s.eye(12)
        absolute=s.kronecker_product(s.eye(4),s.diag(*[
            abs(case["kinetic_color"][j,j]+mass) for j in range(3)]))
        correction=absolute-kinetic-mass*s.eye(12)
        original_skew=cfull*dirac
        evaluate=complex_pfaffian_function(full_basis*original_skew*full_basis.T)
        evaluate_original=complex_pfaffian_function(original_skew)
        coeff={}
        all_cauchy_binet=True
        coordinate_subsets_visited=0
        for degree in range(9):
            for subset in combinations(range(8),degree):
                if degree%2:
                    coeff[subset]=s.Integer(0)
                    continue
                physical_subset=tuple(selected[j] for j in subset)
                complement=tuple(j for j in range(12) if j not in physical_subset)
                # Ordered Berezin coefficients differ by only this exact
                # insertion sign; no physical coordinate is dropped.
                coeff[subset]=s.cancel(sign_of_subset_first(physical_subset)
                                       *evaluate(complement)/pf(cfull))
                minors=row_wedge_minors(rows,subset)
                expanded=s.Integer(0)
                for coordinate_subset in combinations(range(12),degree):
                    coordinate_subsets_visited+=1
                    determinant=minors.get(coordinate_subset,Fraction(0))
                    if determinant:
                        complement_original=tuple(j for j in range(12)
                                                  if j not in coordinate_subset)
                        expanded += (sign_of_subset_first(coordinate_subset)
                                     *s.Rational(determinant.numerator,determinant.denominator)
                                     *evaluate_original(complement_original)/pf(cfull))
                all_cauchy_binet &= s.cancel(expanded-coeff[subset])==0
        norm2=s.cancel(sum(radius**len(subset)*abs2(value) for subset,value in coeff.items()))
        imaginary=s.cancel(pf(cfull*(dirac+s.I*radius*gfull*gram))/pf(cfull))
        majorant=s.cancel(pf(cfull*(dirac+correction+radius*gram))/pf(cfull))
        vacuum=s.cancel(pf(original_skew)/pf(cfull))
        check(name+": all original twelve physical rows and structural relations",
              zero(original_skew+original_skew.T)
              and zero(dirac.adjoint()-gfull*dirac*gfull)
              and zero((dirac+dirac.adjoint())/2-kinetic-mass*s.eye(12))
              and zero((cfull*correction).T+cfull*correction)
              and not zero(gram*kinetic-kinetic*gram))
        check(name+": all 256 ordered source subsets including every parity zero",
              len(coeff)==256 and all(value==0 for subset,value in coeff.items() if len(subset)%2))
        check(name+": independent complete minor sum equals imaginary-chirality norm",
              s.cancel(norm2-abs2(imaginary))==0)
        check(name+": full kinetic real probe bounds all-source norm",
              majorant>=0 and majorant**2>=norm2)
        if mass<0:
            check(name+": correction has exactly the advertised rank and norm",
                  correction.rank()==8
                  and correction == s.kronecker_product(s.eye(4),s.diag(s.Rational(3,4),s.Rational(1,2),0))
                  and s.Rational(3,4)<=2*abs(mass)
                  and original_skew.det()!=0)
        else:
            saturation_tags=(0,2,4,6)
            check(name+": zero original vacuum with retained nonzero four-tag saturation",
                  vacuum==0 and dirac.rank()==8 and coeff[saturation_tags]!=0
                  and correction==s.zeros(12),
                  {"saturation_tags":saturation_tags,"coefficient":str(coeff[saturation_tags])})
        FIXTURES.append({"name":name,"physical_coordinates":12,"external_tags":8,
                         "all_source_subsets":256,"mass":str(mass),"radius":str(radius),
                         "vacuum":str(vacuum),"full_norm_squared":str(norm2),
                         "positive_kinetic_probe":str(majorant),
                         "nonzero_source_coefficients":sum(v!=0 for v in coeff.values()),
                         "correction_rank":correction.rank(),
                         "cauchy_binet_coordinate_subsets_visited":coordinate_subsets_visited})
        cauchy_binet_results.append(all_cauchy_binet
            and coordinate_subsets_visited==sum(comb(8,d)*comb(12,d) for d in range(0,9,2)))
    check("complete source Cauchy–Binet coordinate-minor identity including singular saturation",
          all(cauchy_binet_results),
          "For both full noncommuting compatible source fixtures, all 256 output subsets and every coordinate subset at the same even degree are retained; no inverse at the singular fixture is used.")


def normalization_and_constants():
    eta=Fraction(1,5)
    good=Fraction(7)
    bad_absolute=eta/(1-eta)*good
    bad_signed=-bad_absolute
    physical=good+bad_signed
    check("negative bad vacuum saturates the original signed normalization bound",
          bad_signed<0 and physical>0
          and good/physical==(1-eta)/(1-2*eta)
          and bad_absolute/physical==eta/(1-2*eta),
          {"good_vacuum":str(good),"bad_signed_vacuum":str(bad_signed),
           "original_signed_normalizer":str(physical),"bad_ratio":str(bad_absolute/physical)})
    margin=Fraction(2,7)
    check("all four retained correction degrees have eta over one-minus-two-eta",
          all((eta/(1-eta)*good*margin**(-j))/physical
              ==eta/(1-2*eta)*margin**(-j) for j in range(1,5)))
    check("eta cap produces the exact factor at most two",
          all(eta0/(1-2*eta0)<=2*eta0 for eta0 in [Fraction(0),Fraction(1,100),Fraction(1,5),Fraction(1,4)])
          and Fraction(1,4)/(1-2*Fraction(1,4))==Fraction(1,2))
    A=146279772979200
    r=Fraction(1,1016064)
    check("exact adjustable microbox constant A divided by four",
          A//4==36569943244800 and A%4==0)
    check("exact uniform microbox admission bound",
          Fraction(17,4**16)<=r/8,
          {"microbox_bound":str(Fraction(17,4**16)),"r_over_eight":str(r/8),
           "positive_margin":str(r/8-Fraction(17,4**16))})
    check("original degree-four logarithmic error coefficient is exactly one sixty-fourth",
          Fraction(12**2*4,36864)==Fraction(1,64))
    check("widened degree-four tube first strictly beats old cap at period 57",
          54**2<=3072<57**2 and 54%3==0 and 57%3==0)
    x=s.Symbol("x",real=True)
    check("complete quartic heat-count inequality is an exact nonnegative factorization",
          s.expand(8*(1+x**4)-(1+x)**4-(x-1)**2*(7*x**2+10*x+7))==0)
    exp2_upper=sum((Fraction(2**j,factorial(j)) for j in range(9)),Fraction(0))
    exp2_upper+=Fraction(5,4)*Fraction(2**9,factorial(9))
    check("rational exponential tail supports e-squared less than eight",
          exp2_upper<8,
          {"exp_two_upper_bound":str(exp2_upper),"tail_ratio_upper_bound":"1/5"})
    check("adaptive complete rank constants 384 and 24",
          6*8*8==384 and Fraction(384,16)==24)
    check("finite adaptive endpoint admits the claimed degree and entropy comparisons",
          384+Fraction(24,1000000)*288**2<=288**2
          and 288*288**8<=288**9
          and 144*288**8*(288+2)<=288*288**9<=288**10
          and Fraction(1,1000*288)<Fraction(1,2592))
    difference_vacuum=Fraction(250000,1016064)-Fraction(216,1000000)-Fraction(1,8)
    difference_source=Fraction(250000,1016064)-Fraction(240,1000000)-Fraction(1,8)
    check("adaptive equation ten exact positive rational difference",
          difference_vacuum==Fraction(119895049,992250000) and difference_vacuum>0,
          str(difference_vacuum))
    check("adaptive equation sixteen exact positive rational difference",
          difference_source==Fraction(23974247,198450000) and difference_source>0,
          str(difference_source))
    check("vacuum entropy 3462 retains every polynomial contribution",
          3458==2+9*384 and 216==9*24 and 3462==3458+4)
    check("all-source entropy 3846 and five-times-output-count are exact",
          3846==4+2+10*384 and 240==10*24
          and all(5*outputs==10*(outputs//2) for outputs in range(0,34,2)))
    parity_cases=[]
    for even in [Fraction(1),Fraction(3,2),Fraction(11)]:
        for ratio in [Fraction(0),Fraction(1,4),Fraction(3,5),Fraction(4,5)]:
            odd=even*ratio
            cost=(even+odd)/(even-odd)
            error=cost-1
            parity_cases.append((cost<=4)==(error<=3)==(5*odd<=3*even))
            parity_cases.append(cost-4==(5*odd-3*even)/(even-odd))
    check("parity error at most three iff cost at most four with original signed denominator",
          all(parity_cases)
          and (Fraction(5)+Fraction(3))/(Fraction(5)-Fraction(3))==4)


def main():
    parser=argparse.ArgumentParser()
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check",action="store_true",help="Replay and compare the frozen certificate")
    group.add_argument("--output",nargs="?",const=str(ROOT/"integrated_kinetic_comparison_certificate.json"),
                       help="Generate a certificate, optionally at a specified path")
    args=parser.parse_args()
    complete_pfaffian_expansion()
    complete_source_fixtures()
    normalization_and_constants()
    dependencies=[]
    for name in ["integrated_kinetic_comparison.md","adaptive_mass_tube.md",Path(__file__).name]:
        data=(ROOT/name).read_bytes()
        dependencies.append({"path":name,"sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data)})
    certificate={
        "human_operator":"Li Botao","actual_ai_system":"ChatGPT, GPT-6 Astra Pro",
        "computation_author":"/root/physical_current","analytic_proof_author":"/root",
        "input_commit":"c8445b5a2f305f4a6599b312748db00fc878ce47",
        "all_checks_passed":True,"declared_grouped_check_count":len(CHECKS),
        "finite_scope":"Exact full twelve-coordinate Pfaffian algebra, every even coordinate subset, complete eight-output source fixtures including actual matrix-kernel saturation, signed-normalization scalar algebra, and rational constants. These auxiliary matrices are not asserted to be original Wilson fields. No rare-event or arbitrary-cutoff analytic conclusion is inferred from finite checking.",
        "dependencies":dependencies,"checks":CHECKS,"fixtures":FIXTURES,
    }
    rendered=json.dumps(certificate,indent=2,ensure_ascii=False)+"\n"
    target=ROOT/"integrated_kinetic_comparison_certificate.json" if args.check else Path(args.output)
    if args.check:
        if target.read_text()!=rendered:
            raise AssertionError("Frozen certificate or proof/verifier hashes differ from exact replay")
    else:
        target.write_text(rendered)
    print(json.dumps({"all_checks_passed":True,"declared_grouped_check_count":len(CHECKS),
                      "even_coordinate_subsets":2048,"complete_source_subsets_per_fixture":[256,256],
                      "certificate":str(target)},indent=2))


if __name__=="__main__":
    main()
