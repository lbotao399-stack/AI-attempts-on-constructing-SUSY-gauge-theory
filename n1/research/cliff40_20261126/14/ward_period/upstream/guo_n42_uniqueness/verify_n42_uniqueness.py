#!/usr/bin/env python3
"""Outward N=42 first-mass-derivative certificate for the original full Ward probe.

The value computation retains Shaoyang Guo's pinned PR163 program unchanged
in vendor/. This file differentiates its exact finite-pole formula, with no
finite differences, spatial-mode truncation, background sampling, or source change.
Author: ChatGPT GPT-6 Astra Pro, ward_audit agent; human operator Li Botao.
"""
import argparse
from fractions import Fraction
import hashlib
import importlib.util
from itertools import combinations_with_replacement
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
    return D,H,dD,dH,max(abs(v).b for v in (c1,c2,tau1,tau2,s1,s2)), max(abs(v).b for v in (dc1,dc2,dtau1,dtau2,ds1,ds2))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--dps", type=int, default=32)
    args = parser.parse_args()
    assert args.dps >= 32
    iv.dps = args.dps
    symbolic_derivative_checks()
    print("PASS exact inherited Git blob and SHA-256", flush=True)
    traces = contractions()
    values = evaluate_with_derivative(42, iv.mpf([-1,1])/2592, traces)
    for name,value in zip(("D*", "H*", "partial_m D*", "partial_m H*",
                           "maximum absolute scaled channel",
                           "maximum absolute scaled channel derivative"), values):
        print(name, value, flush=True)
    D,H,dD,dH,cap,derivative_cap = values
    assert D.a>7737 and D.b<8615
    assert abs(H).b<1592
    assert abs(dD).b<47809
    assert dH.a>245908 and dH.b<449166
    assert cap<203 and derivative_cap<2098
    for numerator in (-1,0):
        endpoint = iv.mpf(numerator)/2592
        endpoint_D,endpoint_H,_ = reference.evaluate(42,endpoint,traces)
        print("mass", str(numerator)+"/2592", "D*",endpoint_D,"H*",endpoint_H,flush=True)
        assert endpoint_D.a>7737
        assert endpoint_H.b< -41 if numerator == -1 else endpoint_H.a>91
    derivative_numerator = 245908*7737-1592*47809
    assert derivative_numerator == 1826478268
    bound = Fraction(derivative_numerator,42*8615**2)
    assert bound == Fraction(913239134,1558582725) and bound>Fraction(1,2)
    print("PASS exact full Ward slope lower bound",bound,"> 1/2",flush=True)
    epsilon,epsilon_derivative = Fraction(1,20),Fraction(1,1)
    determinant_error = 4*203*epsilon+2*epsilon**2
    derivative_error = 4*203*epsilon_derivative+4*2098*epsilon+4*epsilon*epsilon_derivative
    assert determinant_error == Fraction(8121,200)
    assert derivative_error == Fraction(6159,5)
    assert 245908-derivative_error == Fraction(1223381,5)>0
    assert 7737-determinant_error == Fraction(1539279,200)>0
    assert -41+determinant_error == -Fraction(79,200)<0
    assert 91-determinant_error == Fraction(10079,200)>0
    print("PASS conditional per-channel C1 transfer budgets: value 1/20, derivative 1",flush=True)
    print("RESULT: unique simple full-probe leading root at N=42; fixed-period C1 transfer is analytic input, not a finite-program conclusion.",flush=True)


if __name__ == "__main__":
    main()
