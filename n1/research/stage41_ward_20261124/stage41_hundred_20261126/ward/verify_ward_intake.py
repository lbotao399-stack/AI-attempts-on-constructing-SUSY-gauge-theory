#!/usr/bin/env python3
"""Exact enlarged N=42 source intake and original Ward-root localization.

The value computation retains Shaoyang Guo's pinned PR163 program unchanged
in vendor/. This file differentiates its exact finite-pole formula, with no
finite differences, spatial-mode truncation, background sampling, or source change.
The differentiated formula is inherited from PR164 b821052b, with its return
extended to expose each original channel and derivative separately.
Author: ChatGPT GPT-6 Astra Pro, ward_audit agent; human operator Li Botao.
"""
import argparse
from fractions import Fraction
import hashlib
import importlib.util
from itertools import combinations_with_replacement
import json
from math import factorial
from pathlib import Path

from mpmath import iv
import sympy as sp

VENDOR = Path(__file__).resolve().parent / "vendor/ward_finite_tree_interval.py"
VENDOR_SHA256 = "2db5d2914dcf66a6be847b347bba0c76a53e8574011753a272a500797817095a"
VENDOR_GIT_BLOB = "9c7962c316e36d885f130d6bd80a36193ad1cb82"
data = VENDOR.read_bytes()
assert hashlib.sha256(data).hexdigest() == VENDOR_SHA256
assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == VENDOR_GIT_BLOB
spec = importlib.util.spec_from_file_location("guo_pinned_ward", VENDOR)
reference = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reference)
IDS = reference.IDS
rational_pi = reference.rational_pi
taylor_sin_cos = reference.taylor_sin_cos
contractions = reference.contractions


def symbolic_derivative_checks():
    """Check the differentiated rational/pole identities before interval use."""
    mass, w, sine_square, defect_square = sp.symbols(
        "mass w sine_square defect_square", real=True)
    b = 1 + mass + w
    vf = ((mass+w)**2 + sine_square) / (2*b)
    assert sp.factor(sp.diff(vf, mass) - ((mass+w)/b-vf/b)) == 0
    v = sp.symbols("v", positive=True)
    sf = sp.sqrt(v*(v+2))
    assert sp.simplify(sp.diff(sf, v) - (v+1)/sf) == 0
    rf = 1/(1+v+sf)
    assert sp.simplify(sp.diff(rf, v) + rf**2*(1+(v+1)/sf)) == 0
    sf_m = sp.Function("sinh_pole")(mass)
    scalar = (w*w+defect_square+2*mass*(1+w)+mass*mass)/(4*b*b*sf_m)
    rhs = 1/(2*b*sf_m) - scalar*(2/b+sp.diff(sf_m,mass)/sf_m)
    assert sp.simplify(sp.diff(scalar,mass)-rhs) == 0
    print("PASS exact differentiated rational and pole identities", flush=True)


def evaluate_with_derivative(N,m,traces):
    t=N//3
    # Midpoint real spatial link symbols; boson pole symbols are constructed
    # algebraically below. No floating inputs or infinite momentum truncation.
    pi=rational_pi()
    halves=[taylor_sin_cos(pi*j/N) for j in range(N//2+1)]
    ws=[2*t[0] for t in halves]
    hs=[t[1] for t in halves]
    ss=[taylor_sin_cos(2*pi*j/N)[0] for j in range(N//2+1)]
    vals=[[iv.mpf(0) for _ in range(6)] for _ in range(3)]
    derivatives=[[iv.mpf(0) for _ in range(6)] for _ in range(3)]
    total=0

    def poles(cosh_minus_one):
        v=cosh_minus_one
        sh=iv.sqrt(v*(v+2))
        assert sh.a>0
        return sh,1/(1+v+sh)

    for jp in combinations_with_replacement(range(N//2+1),3):
        sizes=[jp.count(j) for j in set(jp)]
        mult=6
        for c in sizes:
            mult//=factorial(c)
        mult *= 2**sum(0<j<N//2 for j in jp)
        total += mult
        if jp==(0,0,0): continue
        ws3=[ws[j] for j in jp]; hs3=[hs[j] for j in jp]; ss3=[ss[j] for j in jp]
        d=[v*v/2 for v in ws3]; w=sum(d)
        sb,rb=poles(w)
        W=[iv.mpc(0,iv.sqrt(2*w))]+ws3
        C=[iv.sqrt(1+w/2)]+hs3
        # Analytically continued real-axis clover polynomial, no conjugate.
        rows=[]
        for i,j in IDS:
            v=[iv.mpf(0) for _ in range(4)]
            v[j]=C[i]*C[j]*W[i];v[i]=-C[i]*C[j]*W[j]
            rows.append(v)
        gram=[[sum(v[i]*u[i] for i in range(4)) for u in rows] for v in rows]
        b=1+m+w
        vf=((m+w)**2+sum(v*v for v in ss3))/(2*b)
        sf,rf=poles(vf)
        dvf=(m+w)/b-vf/b
        dsf=(vf+1)*dvf/sf
        drf=-rf*rf*(dvf+dsf)
        norm_b=3/(2*sb*(1-rb**N))
        norm_f=1+rf**N
        dnorm_f=N*rf**(N-1)*drf
        scalar=(w*w+sum(v*v for v in d)+2*m*(1+w)+m*m)/(4*b*b*sf)
        dscalar=1/(2*b*sf)-scalar*(2/b+dsf/sf)
        for dti,tm in enumerate((t-1,t,t+1)):
            bn,bf=rb**tm,rb**(N-tm)
            fn,ff=rf**tm,rf**(N-tm)
            dfn,dff=tm*rf**(tm-1)*drf,(N-tm)*rf**(N-tm-1)*drf
            X=[[iv.mpc(g.real*(bn+bf)*norm_b,g.imag*(bn-bf)*norm_b)
                for g in row] for row in gram]
            Y=[scalar*(fn-ff)/norm_f,(fn+ff)/(2*b*norm_f)]
            Y += [iv.mpc(0,v*(fn-ff)/(2*b*sf*norm_f)) for v in ss3]
            dY=[(dscalar*(fn-ff)+scalar*(dfn-dff))/norm_f-Y[0]*dnorm_f/norm_f,
                (dfn+dff)/(2*b*norm_f)-Y[1]*(1/b+dnorm_f/norm_f)]
            dY += [iv.mpc(0,v*((dfn-dff)/(2*b*sf*norm_f)-
                (fn-ff)/(2*b*sf*norm_f)*(1/b+dsf/sf+dnorm_f/norm_f))) for v in ss3]
            for i,terms in enumerate(traces):
                if (dti==1)!=(i<2): continue
                vals[dti][i] += mult*sum(coef*(X[a][bb]*Y[k]).real for a,bb,k,coef in terms)
                derivatives[dti][i] += mult*sum(coef*(X[a][bb]*dY[k]).real for a,bb,k,coef in terms)
    assert total==N**3
    for dti,tm in enumerate((t-1,t,t+1)):
        p=1+m
        fn,ff=p**(N-tm-1),p**(tm-1)
        Y=[(fn-ff)/(2*(p**N+1)),(fn+ff)/(2*(p**N+1))]
        dfn=(N-tm-1)*p**(N-tm-2)
        dff=(tm-1)*p**(tm-2)
        dnorm=2*N*p**(N-1)
        norm=2*(p**N+1)
        dY=[(dfn-dff)/norm-Y[0]*dnorm/norm,
            (dfn+dff)/norm-Y[1]*dnorm/norm]
        for i,terms in enumerate(traces):
            if (dti==1)!=(i<2): continue
            vals[dti][i] += sum(coef*Y[k]*(-2 if a<3 else 1)/N
                                for a,b,k,coef in terms if a==b and k<2)
            derivatives[dti][i] += sum(coef*dY[k]*(-2 if a<3 else 1)/N
                                for a,b,k,coef in terms if a==b and k<2)
    c1,c2=[N*v for v in vals[1][:2]]
    tau1,tau2,s1,s2=[N*N*(b-a)/2 for a,b in zip(vals[0][2:],vals[2][2:])]
    D=c1*tau2-c2*tau1 # N^9 delta / g^4, limiting g->0
    H=s2*tau1-s1*tau2 # N^10 H_bare / g^4, limiting g->0
    dc1,dc2=[N*v for v in derivatives[1][:2]]
    dtau1,dtau2,ds1,ds2=[N*N*(b-a)/2 for a,b in zip(derivatives[0][2:],derivatives[2][2:])]
    dD=dc1*tau2+c1*dtau2-dc2*tau1-c2*dtau1
    dH=ds2*tau1+s2*dtau1-ds1*tau2-s1*dtau2
    return (c1,c2,tau1,tau2,s1,s2),(dc1,dc2,dtau1,dtau2,ds1,ds2), (D,H,dD,dH)



def exact_bounds(value):
    """Convert finite binary interval endpoints to exact rational numbers."""
    def endpoint(raw):
        sign, mantissa, exponent, bitcount = raw
        assert bitcount >= 0
        if exponent >= 0:
            return Fraction((-1)**sign * mantissa * 2**exponent)
        return Fraction((-1)**sign * mantissa, 2**(-exponent))
    return tuple(endpoint(raw) for raw in value._mpi_)


def require_between(value, lower, upper):
    low, high = exact_bounds(value)
    assert Fraction(lower) < low <= high < Fraction(upper), (low, high)


def record(intervals):
    return [[str(x) for x in exact_bounds(value)] for value in intervals]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--precision", type=int, default=40)
    parser.add_argument("--json", type=Path, default=Path("certificate.json"))
    args = parser.parse_args()
    assert args.precision >= 32
    iv.dps = args.precision
    symbolic_derivative_checks()
    traces = contractions()
    names = ("c1", "c2", "tau1", "tau2", "s1", "s2")
    derivative_caps = tuple(map(Fraction, (50, 65, 806, 1229, 930, 2098)))

    print("Checking complete N=42 cap, all 42^3 spatial momenta.", flush=True)
    channels, derivatives, determinants = evaluate_with_derivative(
        42, iv.mpf([-1, 1])/2592, traces)
    for name, value, derivative, cap in zip(names, channels, derivatives, derivative_caps):
        require_between(derivative, -cap, cap)
        print(name, "whole-cap value", value, "mass derivative", derivative, flush=True)
    require_between(derivatives[5], -2098, -1491)
    D, H, dD, dH = determinants
    require_between(D, 7737, 8615)
    require_between(H, -1592, 1592)
    require_between(dD, -47809, 47809)
    require_between(dH, 245908, 449166)

    print("Checking exact zero-mass anchors.", flush=True)
    zero, zero_derivatives, zero_determinants = evaluate_with_derivative(
        42, iv.mpf(0), traces)
    zero_caps = (Fraction(1, 3000), Fraction(423, 10), Fraction(194),
                 Fraction(1, 4), Fraction(2), Fraction(1, 2))
    for name, value, cap in zip(names, zero, zero_caps):
        require_between(value, -cap, cap)
        print(name, "at zero", value, flush=True)
    require_between(zero[2], -194, Fraction(-387, 2))
    require_between(zero_determinants[0], 8172, 8173)
    require_between(zero_determinants[1], 91, 92)

    sharp_caps = (Fraction(1, 50), Fraction(43), Fraction(195),
                  Fraction(3, 4), Fraction(5, 2), Fraction(4, 3))
    for anchor, derivative_cap, cap in zip(zero_caps, derivative_caps, sharp_caps):
        assert anchor + derivative_cap/2592 < cap
    assert Fraction(-387, 2) + derivative_caps[2]/2592 < -193
    assert sum(derivative_caps[2:]) == 5063
    assert sum(zero_caps[2:]) + sum(derivative_caps[2:])/2592 < 199
    assert 8172-Fraction(47809, 2592) > 8153
    assert 8173+Fraction(47809, 2592) < 8192
    leading_Hprime_floor = (1491*193-Fraction(4, 3)*806
                           -Fraction(3, 4)*930-Fraction(5, 2)*1229)
    assert leading_Hprime_floor == Fraction(848755, 3)
    print("PASS full-cap D*: (8153,8192); H*' >", leading_Hprime_floor, flush=True)

    print("Checking inherited negative face.", flush=True)
    left_channels, left_derivatives, left_determinants = evaluate_with_derivative(
        42, -iv.mpf(1)/2592, traces)
    require_between(left_determinants[1], -42, -41)
    print("H*(-1/2592)", left_determinants[1], flush=True)

    print("Checking rational leading-root center.", flush=True)
    center = Fraction(-2652487715318, 10**16)
    center_channels, center_derivatives, center_determinants = evaluate_with_derivative(
        42, iv.mpf(center.numerator)/center.denominator, traces)
    require_between(center_determinants[1], Fraction(-23, 10**13), 0)
    print("H*(-2652487715318/10^16)", center_determinants[1], flush=True)
    root_left = Fraction(-26524877153180, 10**17)
    root_right = Fraction(-26524877153179, 10**17)
    assert root_left == center
    assert root_right-root_left == Fraction(1, 10**17)
    assert Fraction(23, 10**13)/leading_Hprime_floor < root_right-center
    print("PASS leading root in", root_left, root_right, flush=True)

    # Bounds for full integrated source coefficients, never sampled backgrounds.
    source_value_error = Fraction(1, 5)
    source_derivative_error = Fraction(1000)
    Herror = 199*source_value_error + 2*source_value_error**2
    dHerror = (199*source_derivative_error+5063*source_value_error
               +4*source_value_error*source_derivative_error)
    actual_Hprime_floor = leading_Hprime_floor-dHerror
    assert Herror == Fraction(997, 25)
    assert dHerror == Fraction(1004063, 5)
    assert -41+Herror == Fraction(-28, 25) < 0
    assert 91-Herror == Fraction(1278, 25) > 0
    assert actual_Hprime_floor == Fraction(1231586, 15)
    rows = []
    for c_error, slope_target in ((1, Fraction(1, 5)),
                                  (10, Fraction(1, 6)),
                                  (40, Fraction(1, 9))):
        Derror = ((195+Fraction(3, 4))*c_error
                  +(43+Fraction(1, 50))*source_value_error
                  +2*c_error*source_value_error)
        assert Derror == Fraction(3923, 20)*c_error+Fraction(2151, 250)
        Dlower, Dupper = 8153-Derror, 8192+Derror
        assert Dlower > 0
        root_slope_floor = actual_Hprime_floor/(42*Dupper)
        assert root_slope_floor > slope_target
        row = dict(c_value_error=str(c_error), D_error=str(Derror),
                   D_lower=str(Dlower), D_upper=str(Dupper),
                   root_slope_lower=str(root_slope_floor),
                   simpler_root_slope_lower=str(slope_target))
        rows.append(row)
        print("PASS anisotropic row", row, flush=True)
    assert rows[-1]["D_lower"] == "74599/250"
    assert rows[-1]["D_upper"] == "4011651/250"
    assert rows[-1]["root_slope_lower"] == "30789650/252734013"
    shift = Herror/leading_Hprime_floor
    assert shift == Fraction(2991, 21218875)
    assert root_right+shift < Fraction(-1, 8100)
    response = (199+4*source_value_error)/actual_Hprime_floor
    assert response == Fraction(2997, 1231586) < Fraction(1, 400)
    print("PASS actual-root shift <", shift, "; root < -1/8100", flush=True)
    print("PASS root-response constant <=", response, "< 1/400", flush=True)

    # The common normalizer cancels in the exact original quotient; no
    # individual channel normalization, source deletion, or inverse is used.
    z, z0, c1, c2, t1, t2, s1, s2 = sp.symbols(
        "z z0 c1 c2 t1 t2 s1 s2", nonzero=True)
    common = z0/z
    h = s2*t1-s1*t2
    det = c1*t2-c2*t1
    assert sp.cancel((common*s2*common*t1-common*s1*common*t2)/
                     (42*(common*c1*common*t2-common*c2*common*t1))
                     -h/(42*det)) == 0
    print("PASS inherited exact common-normalizer cancellation", flush=True)
    receipt = dict(
        status="PASS",
        scope="N42 leading exact certificate and conditional full-signed-source intake",
        finite_positive_coupling_threshold_certified=False,
        running_coupling_trajectory_certified=False,
        precision=args.precision,
        source_commit="6a83c0ae51bc764084a36d3e99eaeb08378e8759",
        source_blob=VENDOR_GIT_BLOB, source_sha256=VENDOR_SHA256,
        inherited_derivative_commit="b821052b7fdfa08f2d743ae25e694efef1b0e5fa",
        inherited_derivative_blob="cb6e313f7d06dd0ba8201cb1a57244a0cedb466c",
        channel_order=list(names), channel_derivative_caps=list(map(str, derivative_caps)),
        sharp_channel_caps=list(map(str, sharp_caps)),
        whole_cap_channels=record(channels),
        whole_cap_derivatives=record(derivatives),
        whole_cap_determinants=record(determinants),
        zero_channels=record(zero),
        zero_determinants=record(zero_determinants),
        negative_face_H=record([left_determinants[1]])[0],
        root_center_H=record([center_determinants[1]])[0],
        leading_root_interval=[str(root_left), str(root_right)],
        leading_Hprime_lower=str(leading_Hprime_floor),
        tau_s_value_error=str(source_value_error),
        tau_s_derivative_error=str(source_derivative_error),
        c_derivative_error_required=False,
        H_error=str(Herror), Hprime_error=str(dHerror),
        actual_Hprime_lower=str(actual_Hprime_floor),
        intake_rows=rows,
        actual_root_shift=str(shift),
        actual_root_interval=["-1/2592", "-1/8100"],
        root_response_constant=str(response))
    args.json.write_text(json.dumps(receipt, indent=2)+"\n")
    print("PASS certificate written to", args.json, flush=True)


if __name__ == "__main__":
    main()
