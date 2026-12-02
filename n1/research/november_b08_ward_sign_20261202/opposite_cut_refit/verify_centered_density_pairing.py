#!/usr/bin/env python3
"""Complete density-force centering and opposite-cut exact algebra.

Universal multiplier identities plus complete finite four-output fixtures.
The sharp norm constant and heavy/spatial cancellation are inherited from
the pinned concurrent spectral_transport_leakage.md. Their replay is a
supporting algebra check, not a claim of new theorems.
No original gauge quadrature or physical residual-smallness claim.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from pathlib import Path


@dataclass(frozen=True)
class ComplexRational:
    real: Fraction = Fraction(0)
    imag: Fraction = Fraction(0)

    def __post_init__(self):
        object.__setattr__(self, "real", Fraction(self.real))
        object.__setattr__(self, "imag", Fraction(self.imag))

    @staticmethod
    def cast(other):
        return other if isinstance(other, ComplexRational) else ComplexRational(other)

    def __add__(self, other):
        other = self.cast(other)
        return type(self)(self.real + other.real, self.imag + other.imag)

    __radd__ = __add__

    def __neg__(self):
        return type(self)(-self.real, -self.imag)

    def __sub__(self, other):
        return self + -self.cast(other)

    def __rsub__(self, other):
        return self.cast(other) + -self

    def __mul__(self, other):
        other = self.cast(other)
        return type(self)(self.real * other.real - self.imag * other.imag,
                          self.real * other.imag + self.imag * other.real)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.cast(other)
        return self * other.conjugate() * (1 / other.square())

    def conjugate(self):
        return type(self)(self.real, -self.imag)

    def square(self):
        return self.real * self.real + self.imag * self.imag


ZERO = ComplexRational()
ONE = ComplexRational(1)
CHECKS = 0
HISTORY_PAIRS = 0


def require(predicate, label):
    global CHECKS
    CHECKS += 1
    if not predicate:
        raise AssertionError(label)


def gamma(vector):
    return [vector[2], vector[3], vector[0], vector[1]]


def coherent_adjoint(vector):
    # Original real matrix -C gamma_0 = [[0, epsilon],[-epsilon,0]].
    return [vector[3], -vector[2], -vector[1], vector[0]]


def dot(left, right):
    return sum((a.conjugate() * b for a, b in zip(left, right)), ZERO)


def empty_mark():
    return [[[ZERO for _ in range(4)] for _ in range(4)] for _ in range(4)]


def scale_mark(scalar, mark):
    return [[[scalar * x for x in mark[r][s]] for s in range(4)] for r in range(4)]


def add_marks(left, right):
    return [[[left[r][s][a] + right[r][s][a] for a in range(4)]
             for s in range(4)] for r in range(4)]


def gamma_mark(mark):
    return [[gamma(mark[r][s]) for s in range(4)] for r in range(4)]


def derivative(mark, eigenvalues):
    return [[[(eigenvalues[r] / eigenvalues[s] -
               eigenvalues[s] / eigenvalues[r]) * x / 2
              for x in mark[r][s]] for s in range(4)] for r in range(4)]


def base_marks():
    current = empty_mark()
    electric = empty_mark()
    for number, (r, s) in enumerate([(0, 1), (0, 2), (3, 1), (3, 2)]):
        forward = [
            ComplexRational(number + 1, Fraction(1, 11)),
            ComplexRational(number + 2, Fraction(1, 13)),
            ComplexRational(number + 3, Fraction(-1, 17)),
            ComplexRational(-number - 1, Fraction(1, 19)),
        ]
        forward_electric = [
            ComplexRational(2, Fraction(number + 1, 7)),
            ComplexRational(-1, Fraction(-number - 1, 5)),
            ComplexRational(1, Fraction(number + 1, 3)),
            ComplexRational(2, Fraction(1, 2)),
        ]
        current[r][s] = forward
        current[s][r] = coherent_adjoint([x.conjugate() for x in forward])
        electric[r][s] = forward_electric
        electric[s][r] = coherent_adjoint(
            [x.conjugate() for x in forward_electric])
    return current, electric


def contribution(left, right, eigenvalues, period, clock, r, s):
    partition = sum(x ** period for x in eigenvalues)
    weight = (eigenvalues[r] ** (clock - 2) *
              eigenvalues[s] ** (period - clock - 2) /
              (period ** 3 * partition))
    return weight * dot(left[r][s], right[r][s])


def form(left, right, eigenvalues, period, clock):
    return sum((contribution(left, right, eigenvalues, period, clock, r, s)
                for r in range(4) for s in range(4)), ZERO)


def check_source(mark, sign, label):
    parity = (1, -1, -1, 1)
    for r in range(4):
        for s in range(4):
            expected = coherent_adjoint(mark[r][s])
            for a in range(4):
                require(mark[s][r][a].conjugate() == sign * expected[a],
                        label + " full coherent adjunction")
                require(parity[r] * parity[s] * mark[r][s][a] == -mark[r][s][a],
                        label + " full odd parity")



@dataclass(frozen=True)
class QuadraticRational:
    rational: Fraction = Fraction(0)
    root: Fraction = Fraction(0)

    def __post_init__(self):
        object.__setattr__(self, "rational", Fraction(self.rational))
        object.__setattr__(self, "root", Fraction(self.root))

    @staticmethod
    def cast(other):
        return other if isinstance(other, QuadraticRational) else QuadraticRational(other)

    def __add__(self, other):
        other = self.cast(other)
        return type(self)(self.rational + other.rational, self.root + other.root)
    __radd__ = __add__

    def __neg__(self):
        return type(self)(-self.rational, -self.root)

    def __sub__(self, other):
        return self + -self.cast(other)

    def __rsub__(self, other):
        return self.cast(other) + -self

    def __mul__(self, other):
        other = self.cast(other)
        return type(self)(self.rational * other.rational + 2 * self.root * other.root,
                          self.rational * other.root + self.root * other.rational)
    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.cast(other)
        denominator = other.rational**2 - 2 * other.root**2
        if denominator == 0:
            raise ZeroDivisionError
        return self * type(self)(other.rational/denominator, -other.root/denominator)

    def __rtruediv__(self, other):
        return self.cast(other) / self

    def sign(self):
        a, b = self.rational, self.root
        if a == 0:
            return (b > 0) - (b < 0)
        if b == 0:
            return (a > 0) - (a < 0)
        if a > 0 and b > 0:
            return 1
        if a < 0 and b < 0:
            return -1
        squared_difference = a*a - 2*b*b
        if a > 0:
            return (squared_difference > 0) - (squared_difference < 0)
        return (squared_difference < 0) - (squared_difference > 0)


QZERO = QuadraticRational()
QONE = QuadraticRational(1)
SQRT2 = QuadraticRational(0, 1)
LIMIT = QuadraticRational(8, Fraction(-16, 3))


def pclean(value):
    return {key: coefficient for key, coefficient in value.items() if coefficient != QZERO}


def pconstant(value):
    return {(0, 0, 0): QuadraticRational.cast(value)} if value != 0 else {}


def patom(r=0, s=0, gamma_power=0):
    return {(r, s, gamma_power): QONE}


def padd(*values):
    result = {}
    for value in values:
        for key, coefficient in value.items():
            result[key] = result.get(key, QZERO) + coefficient
    return pclean(result)


def pscale(coefficient, value):
    return pclean({key: QuadraticRational.cast(coefficient)*c
                   for key, c in value.items()})


def pmul(left, right):
    result = {}
    for (r, s, g), a in left.items():
        for (u, v, h), b in right.items():
            key = (r+u, s+v, (g+h) % 2)
            result[key] = result.get(key, QZERO) + a*b
    return pclean(result)


def universal_algebra():
    r, s, gamma0 = patom(1, 0), patom(0, 1), patom(0, 0, 1)
    total, difference = padd(r,s), padd(r, pscale(-1,s))
    denominator = padd(pscale(3,total),pmul(difference,gamma0))
    force_numerator = padd(pscale(-3,difference),pscale(-1,pmul(total,gamma0)))
    spatial_numerator = pscale(2,padd(pscale(-1,difference),pmul(total,gamma0)))
    derivative = pscale(Fraction(1,2),padd(patom(1,-1),pscale(-1,patom(-1,1))))
    average = pscale(Fraction(1,2),padd(patom(1,-1),patom(-1,1)))
    outer = padd(average,pconstant(Fraction(5,4)))
    raw_spatial = padd(pscale(-1,derivative),
                       pmul(padd(pconstant(Fraction(1,2)),average),gamma0))
    require(padd(pscale(3,force_numerator),pmul(gamma0,denominator),
                 pscale(8,difference)) == {},
            "complete centered force numerator")
    require(padd(pscale(3,pmul(total,force_numerator)),
                 pmul(pmul(total,gamma0),denominator),
                 pscale(16,pmul(pmul(r,s),derivative))) == {},
            "exact full derivative factor after centering")
    positive_square = padd(
        pscale(QuadraticRational(6,-4),total),
        pscale(2,pmul(difference,gamma0)))
    bound_difference = padd(
        pscale(3*LIMIT,pmul(total,denominator)),
        pscale(-16,pmul(r,s)))
    require(bound_difference == pmul(positive_square,positive_square),
            "universal full-spinor sharp positive square")
    require(LIMIT == 8/(3*(3+2*SQRT2)), "exact sharp constant")
    require(LIMIT.sign() == 1, "sharp coefficient positive")
    require((QuadraticRational(Fraction(1,2))-LIMIT).sign() == 1,
            "sharp coefficient strictly below one half")
    require((QuadraticRational(7)-6*SQRT2).sign() == -1,
            "strict coefficient comparison without floating point")
    # Complete spatial multiplier bound follows from a positive product.
    spatial_half = padd(pscale(-1,difference),pmul(total,gamma0))
    require(padd(pmul(denominator,denominator),
                 pscale(-1,pmul(spatial_half,spatial_half))) ==
            pscale(8,pmul(total,padd(total,pmul(difference,gamma0)))),
            "complete spatial multiplier bound identity")
    require(pmul(outer,spatial_numerator) == pmul(raw_spatial,denominator),
            "both native full-residual spatial orders cancel")
    require(padd(pmul(outer,force_numerator),
                 pmul(padd(derivative,pscale(Fraction(3,4),gamma0)),
                      denominator)) == {},
            "complete full-residual force coefficient returns original residual")
    require(pscale(16,pmul(pmul(r,s),outer)) ==
            pmul(padd(pscale(3,total),pscale(-1,pmul(difference,gamma0))),
                 denominator),
            "full residual prefactor removes subunit centered contraction")
    # The full output matrix square has a zero eigenvalue at the sharp pair.
    sharp_scalar = (6-4*SQRT2)*(SQRT2+1)+2*(SQRT2-1)
    opposite_scalar = (6-4*SQRT2)*(SQRT2+1)-2*(SQRT2-1)
    require(opposite_scalar == QZERO and sharp_scalar.sign() == 1,
            "universal coefficient attained at positive complete pair")


def apply_output(scalar, gamma_scalar, vector):
    reflected = gamma(vector)
    return [scalar*x+gamma_scalar*y for x,y in zip(vector,reflected)]


def apply_pair_multiplier(mark, eigenvalues, which):
    result = empty_mark()
    for r in range(4):
        for s in range(4):
            left, right = eigenvalues[r], eigenvalues[s]
            total, difference = left+right, left-right
            denominator = 9*total*total-difference*difference
            require(denominator > 0, "complete multiplier denominator positive")
            if which == "force":
                a = -8*total*difference/denominator
                b = -12*left*right/denominator
            elif which == "spatial":
                a = -8*total*difference/denominator
                b = (2*difference*difference+6*total*total)/denominator
            elif which == "positive_center":
                a = 16*left*right/denominator
                b = -16*left*right*difference/(3*total*denominator)
            elif which == "outer":
                a = (left/right+right/left)/2+Fraction(5,4)
                b = Fraction(0)
            else:
                raise ValueError(which)
            result[r][s] = apply_output(a,b,mark[r][s])
    return result


def transport_reader(mark, eigenvalues, twice_shift):
    return [[[x*(eigenvalues[r]/eigenvalues[s])**twice_shift
              for x in mark[r][s]] for s in range(4)] for r in range(4)]


def fixture(period):
    eigenvalues = tuple(Fraction(1,2**n) for n in range(4))
    clock = period//3
    current,electric = base_marks()
    magnetic = add_marks(current,scale_mark(-1,electric))
    raw_spatial = add_marks(scale_mark(2,current),scale_mark(-1,electric))
    spatial = apply_pair_multiplier(raw_spatial,eigenvalues,"spatial")
    force = add_marks(apply_pair_multiplier(electric,eigenvalues,"force"),spatial)
    centered = add_marks(add_marks(force,scale_mark(Fraction(1,3),gamma_mark(electric))),
                         scale_mark(-1,spatial))
    derivative_current = derivative(current,eigenvalues)
    derivative_electric = derivative(electric,eigenvalues)
    derivative_magnetic = derivative(magnetic,eigenvalues)
    null = gamma_mark(current)
    require(centered == scale_mark(-1,apply_pair_multiplier(
        derivative_electric,eigenvalues,"positive_center")),
        "all ordered-pair full-spinor centered identity")
    for label,mark,sign in [
        ("current",current,1),("electric",electric,1),("magnetic",magnetic,1),
        ("raw rooted column",raw_spatial,1),("whole spatial force",spatial,-1),
        ("whole density force",force,-1),("centered whole density force",centered,-1),
    ]:
        check_source(mark,sign,label)

    pair=lambda left,right,at=clock: form(left,right,eigenvalues,period,at)
    G=-pair(current,derivative_current).real
    slope=pair(current,gamma_mark(derivative_current)).real
    require(G>abs(slope), "actual fixture original weight positive")
    weighted_pair=lambda left,right,at=clock: (
        G*pair(left,right,at)+slope*pair(left,gamma_mark(right),at))
    weighted_norm=lambda mark,at=clock: weighted_pair(mark,mark,at).real
    require(weighted_pair(derivative_current,null)==ZERO,
            "original complete null reader")
    numerator=weighted_pair(derivative_current,gamma_mark(electric)).real
    require(weighted_pair(derivative_current,centered).real==
            weighted_pair(derivative_current,force).real+numerator/3
            -weighted_pair(derivative_current,spatial).real,
            "full original Ward density pairing")
    require(weighted_pair(derivative_current,centered)==
            weighted_pair(derivative_electric,centered)+
            weighted_pair(derivative_magnetic,centered),
            "full magnetic derivative cross term retained")

    electric_residual=add_marks(derivative_electric,
                                scale_mark(Fraction(3,4),gamma_mark(electric)))
    restored=apply_pair_multiplier(
        add_marks(scale_mark(-1,force),spatial),eigenvalues,"outer")
    require(restored==electric_residual,
            "whole spatial cancellation restores entire electric residual")
    whole_residual=add_marks(derivative_current,scale_mark(
        Fraction(3,4),gamma_mark(add_marks(electric,scale_mark(-1,magnetic)))))
    remainder=add_marks(derivative_current,
                        scale_mark(Fraction(-3,4),gamma_mark(magnetic)))
    require(whole_residual==add_marks(
        add_marks(scale_mark(Fraction(3,8),null),
                  scale_mark(Fraction(3,8),gamma_mark(add_marks(
                      electric,scale_mark(-1,magnetic))))),remainder),
            "scalar three-eighths split is the stated identity")

    outputs=[]
    for shift in (Fraction(-3),Fraction(-1,2),Fraction(0),
                  Fraction(1,2),Fraction(1),Fraction(3)):
        twice_shift=int(2*shift)
        opposite=clock-twice_shift
        inward=clock+twice_shift
        require(opposite>=4,"opposite four-step arcs nonnegative")
        qnorm=weighted_norm(centered,opposite)
        enorm=weighted_norm(derivative_electric,opposite)
        require((LIMIT*LIMIT*enorm-QuadraticRational(qnorm)).sign()>=0,
                "whole centered-force norm at opposite cut")
        self_pair=weighted_pair(derivative_electric,centered,opposite)
        require(self_pair.imag==0 and self_pair.real<=0,
                "signed complete electric form")
        require((QuadraticRational(self_pair.real)+LIMIT*enorm).sign()>=0,
                "sharp lower endpoint of signed complete electric form")
        opposite_reader=transport_reader(derivative_current,eigenvalues,twice_shift)
        require(weighted_pair(opposite_reader,force,opposite)==
                weighted_pair(derivative_current,force),
                "complete opposite-cut force pairing unchanged")
        require(weighted_pair(opposite_reader,null,opposite)==ZERO,
                "opposite-cut full null pairing exactly zero")
        null_norm=weighted_norm(null,opposite)
        fit=weighted_pair(null,force,opposite)/null_norm
        refitted=add_marks(force,scale_mark(-fit,null))
        require(weighted_pair(opposite_reader,refitted,opposite)==
                weighted_pair(derivative_current,force),
                "complete scalar refit has no pairing leakage")
        require(weighted_pair(null,refitted,opposite)==ZERO,
                "entire opposite-cut minimizing scalar")
        require(weighted_norm(refitted,opposite)==
                weighted_norm(force,opposite)-
                weighted_pair(null,force,opposite).square()/null_norm,
                "full complex opposite-cut squared norm")
        require(weighted_norm(opposite_reader,opposite)==
                weighted_norm(derivative_current,inward),
                "reader norm is the paired inward norm")
        target=weighted_pair(derivative_current,centered)
        budget=LIMIT*LIMIT*weighted_norm(derivative_current,inward)*enorm
        require((budget-QuadraticRational(target.square())).sign()>=0,
                "centered complete density opposite-cut bilinear bound")
        outputs.append({"N":period,"shift":str(shift),
                        "opposite_clock":opposite,"reader_clock":inward,
                        "nonreal_force_fit":bool(fit.imag)})

    # The full residual can vanish while the 3/8 decomposition's absolute
    # remainder reaches exactly its threshold. This is a complete finite
    # algebra control, not a replacement for any original spatial mode.
    electric_zero=add_marks(scale_mark(Fraction(1,2),current),
                            scale_mark(Fraction(-2,3),gamma_mark(derivative_current)))
    magnetic_zero=add_marks(current,scale_mark(-1,electric_zero))
    residual_zero=add_marks(derivative_current,scale_mark(
        Fraction(3,4),gamma_mark(add_marks(electric_zero,scale_mark(-1,magnetic_zero)))))
    require(residual_zero==empty_mark(),"complete zero-heavy-residual control")
    remainder_zero=add_marks(derivative_current,
                             scale_mark(Fraction(-3,4),gamma_mark(magnetic_zero)))
    require(remainder_zero==scale_mark(Fraction(-3,4),gamma_mark(electric_zero)),
            "absolute threshold saturation is exact before scalar fit")
    Nnorm=weighted_norm(null)
    transverse_e=add_marks(gamma_mark(electric_zero),scale_mark(
        -weighted_pair(null,gamma_mark(electric_zero))/Nnorm,null))
    transverse_r=add_marks(remainder_zero,scale_mark(
        -weighted_pair(null,remainder_zero)/Nnorm,null))
    require(weighted_norm(transverse_r)==Fraction(9,16)*weighted_norm(transverse_e),
            "complete fitted threshold saturation")
    require(weighted_pair(derivative_current,gamma_mark(electric_zero)).real<0,
            "threshold-saturating control retains negative Ward numerator")
    return outputs


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--source-cache",required=True,type=Path)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    manifest=json.loads(Path(__file__).with_name("centered_density_sources.json").read_text())
    for entry in manifest["sources"]:
        data=(args.source_cache/entry["filename"]).read_bytes()
        require(len(data)==entry["byte_length"],"immutable source byte length")
        require(hashlib.sha256(data).hexdigest()==entry["sha256"],"immutable source SHA256")
        require(hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
                ==entry["git_blob_sha1"],"immutable source Git blob")
    universal_algebra()
    fixtures=[item for period in (36,39,48) for item in fixture(period)]
    require(any(x["nonreal_force_fit"] for x in fixtures),
            "complex opposite-cut fitting exercised")
    report={
        "status":"pass",
        "exact_assertions":CHECKS,
        "complete_cut_fixtures":len(fixtures),
        "full_fock_states":4,
        "original_spinor_outputs":4,
        "immutable_source_files":len(manifest["sources"]),
        "universal_full_spinor_positive_square":True,
        "sharp_multiplier_bound_inherited":True,
        "heavy_spatial_cancellation_inherited":True,
        "inherited_supplier_commit":"36a8350b928c93aa84a1be1c319dff7405d2d341",
        "assertion_count_is_algebra_checks_not_new_theorems":True,
        "entire_spatial_force_retained":True,
        "physical_gauge_integral_evaluated":False,
        "whole_heavy_residual_absorption_proved":False,
        "score_increment":0,
        "proof_sha256":hashlib.sha256(Path(__file__).with_name(
            "centered_complete_density_pairing.md").read_bytes()).hexdigest(),
        "verifier_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "fixtures":fixtures,
    }
    rendered=json.dumps(report,indent=2)+"\n"
    if args.output:
        args.output.write_text(rendered)
    print(rendered,end="")


if __name__=="__main__":
    main()
