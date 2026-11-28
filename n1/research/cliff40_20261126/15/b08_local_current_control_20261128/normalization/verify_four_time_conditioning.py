#!/usr/bin/env python3
"""Exact algebra and full finite auxiliary controls; no Wilson gauge evaluation."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parent
HEAD = "201720ebb3bd51c92b7aa53740ef96082a27a7e5"
PINS = {
    "physical_current_discrete_wronskian.md": (
        "fea56c07aefea11f69174a4652f3d9c40f340e37",
        "6c87231700ab05dd655cc0944e5f5fae25eef3c21ec7c5818f85927b10db2528"),
    "full_physical_chi_faithfulness.md": (
        "ee95a1b141c71ea87b3517a13e53c56088ebb60c",
        "e3b314c69a94f438107aa726cf397376010fc1cad520c7f49825f6e467a03c17"),
    "full_electric_wronskian_control.md": (
        "139a31fd2e2d88c5f52b09393a306757fc59adee",
        "d2675396204dd1fd382b820fc09691776aa7c02344f1dd0ff1622749f9e3c56b"),
    "original_condition.md": (
        "9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba",
        "14f3a9461664279b81f44b191543be2a2d209ac17ace8fa97be0ba5261a86d1f"),
}
checks = []


def check(name, truth, **details):
    if not truth:
        raise AssertionError(name)
    checks.append({"name": name, "passed": True, **details})


def rational_digest(value):
    return hashlib.sha256(repr(value).encode()).hexdigest()


def ch(root, exponent):
    """cosh(exponent*log(root)), exactly; physical E=2*log(root)."""
    return (root ** exponent + root ** (-exponent)) / 2


def sh(root, exponent):
    return (root ** exponent - root ** (-exponent)) / 2


def channels(N, data, t):
    return (
        sum(a * sh(root, N - 2*t) for root, a, b in data),
        sum(b * ch(root, N - 2*t) for root, a, b in data),
    )


def differences(N, data, t):
    plus = channels(N, data, t+1)
    minus = channels(N, data, t-1)
    return tuple((x-y)/2 for x, y in zip(plus, minus))


def wronskian(N, data, t):
    c1, c2 = channels(N, data, t)
    dc1, dc2 = differences(N, data, t)
    return c1*dc1-c2*dc2


def pair_sum(N, data, t):
    total = Fraction()
    for (ri, ai, bi), (rj, aj, bj) in itertools.combinations(data, 2):
        assert ri < rj
        total += bi*bj*(sh(rj, 2)-sh(ri, 2))*sh(rj/ri, N-2*t)
    return total


def full_pair_expression(N, data, t):
    total = sum(
        (b*b-a*a)*sh(root, 2)*sh(root, N-2*t)*ch(root, N-2*t)
        for root, a, b in data
    )
    for (ri, ai, bi), (rj, aj, bj) in itertools.combinations(data, 2):
        total += (bi*bj-ai*aj)*(sh(ri, 2)+sh(rj, 2))*sh(ri*rj, N-2*t)/2
        total += (bi*bj+ai*aj)*(sh(rj, 2)-sh(ri, 2))*sh(rj/ri, N-2*t)/2
    return total


def clean_bound(N, data):
    assert N % 12 == 0
    c = lambda t: channels(N, data, t)[1]
    determinant = c(N//2)*(c(N//3)+c(N//2))/2-c(5*N//12)**2
    denominator = c(N//2)*(c(N//6)+4*c(N//3)+3*c(N//2))
    return Fraction(192, N)*determinant**2/denominator, determinant


def general_bound(N, data):
    mid, step = N//2, N//12
    c = lambda t: channels(N, data, t)[1]
    four_variance = (
        c(mid)*(c(mid-2*step)+c(mid+2*step)+2*c(mid))
        -(c(mid-step)+c(mid+step))**2
    )
    denominator = c(mid-1)*c(mid-4*step-1)
    bound = Fraction(N, 96*step**2)*four_variance**2/denominator
    return bound, four_variance


def symbolic_checks():
    x = sp.symbols("x", positive=True)
    check("exact second hyperbolic moment",
          sp.expand(((x+x**-1)/2)**2-(1+(x**2+x**-2)/2)/2) == 0)
    check("exact fourth hyperbolic moment",
          sp.expand(8*((x+x**-1)/2)**4
                    -(x**4+x**-4)/2-4*(x**2+x**-2)/2-3) == 0)
    b = sp.symbols("b0:3")
    y = sp.symbols("y0:3")
    moment = sum(b)*sum(bj*yj*yj for bj, yj in zip(b, y))-sum(
        bj*yj for bj, yj in zip(b, y))**2
    pairs = sum(b[i]*b[j]*(y[i]-y[j])**2
                for i in range(3) for j in range(i+1, 3))
    check("complete three-energy variance expansion",
          sp.expand(moment-pairs) == 0)
    a, c, d, e, u, v = sp.symbols("c1 c2 dc1 dc2 tau1 tau2")
    s1, s2 = e-2*u, d-2*v
    delta, numerator, W = a*v-c*u, s2*u-s1*v, a*d-c*e
    check("first inherited two-readout identity",
          sp.expand(a*numerator+e*delta-u*W) == 0)
    check("second inherited two-readout identity",
          sp.expand(c*numerator+d*delta-v*W) == 0)
    check("complete squared vector identity",
          sp.expand(delta**2*(d*d+e*e)
                    -((u*W-a*numerator)**2+(v*W-c*numerator)**2)) == 0)
    check("root identity retains the response ratio",
          sp.expand((a*d-c*e)/2
                    -(a*(d/2)-c*(e/2))) == 0)
    n = sp.symbols("N", positive=True)
    check("clean analytic constant",
          sp.simplify((n/12)**2/(n/6)/8-n/192) == 0)
    step = sp.symbols("step", positive=True)
    check("all-period analytic constant including variance factor four",
          sp.simplify((n/6)/step**2/16-n/(96*step**2)) == 0)
    g, scale, A, B, C, D = sp.symbols("g scale A B C D", positive=True)
    fraction = (A*(B+A)/2-C*C)**2/(A*(D+4*B+3*A))
    rescaled = fraction.subs(
        {A: scale*A, B: scale*B, C: scale*C, D: scale*D},
        simultaneous=True)
    check("complete homogeneity and physical signal power",
          sp.simplify(rescaled-scale**2*fraction) == 0
          and sp.simplify(n**9/g**4/n*(g**2/n**4)**2) == 1)


def spectral_checks():
    patterns = [
        ("zero energy", [(Fraction(1), Fraction(0), Fraction(2))]),
        ("one saturated energy", [(Fraction(3, 2), Fraction(-2), Fraction(2))]),
        ("one unsaturated energy", [(Fraction(3, 2), Fraction(1, 3), Fraction(2))]),
        ("zero and positive", [
            (Fraction(1), Fraction(0), Fraction(2)),
            (Fraction(3, 2), Fraction(-1), Fraction(1))]),
        ("two saturated energies", [
            (Fraction(5, 4), Fraction(-2), Fraction(2)),
            (Fraction(3, 2), Fraction(-3), Fraction(3))]),
        ("four complete energies", [
            (Fraction(1), Fraction(0), Fraction(1)),
            (Fraction(5, 4), Fraction(-2), Fraction(2)),
            (Fraction(3, 2), Fraction(1, 2), Fraction(3)),
            (Fraction(2), Fraction(5), Fraction(5))]),
    ]
    for N in (36, 39, 48, 81, 108):
        for label, raw in patterns:
            data = [(r, a*r**(-(N-4)), b*r**(-(N-4))) for r, a, b in raw]
            W = wronskian(N, data, N//3)
            p = pair_sum(N, data, N//3)
            general, brace = general_bound(N, data)
            ok = W == full_pair_expression(N, data, N//3) and W >= p >= 0
            ok &= W >= general >= 0 and brace >= 0
            mid, step = N//2, N//12
            moments = [sum(
                b*ch(r, N-2*mid)*ch(r, 2*step)**power
                for r, a, b in data) for power in range(3)]
            ok &= brace == 4*(moments[0]*moments[2]-moments[1]**2)
            complete_variance = sum(
                bi*bj*ch(ri, N-2*mid)*ch(rj, N-2*mid)
                *(ch(rj, 2*step)-ch(ri, 2*step))**2
                for (ri, ai, bi), (rj, aj, bj) in itertools.combinations(data, 2))
            ok &= brace == 4*complete_variance
            weight0 = sum(b*ch(r, N-2*mid)**2 for r, a, b in data)
            weight4 = sum(b*ch(r, N-2*mid)**2*ch(r, 2*step)**4
                          for r, a, b in data)
            ok &= weight0 <= channels(N, data, mid-1)[1]
            ok &= weight4 <= channels(N, data, mid-4*step-1)[1]
            for (ri, ai, bi), (rj, aj, bj) in itertools.combinations(data, 2):
                numerator = (ch(rj, 2*step)-ch(ri, 2*step))**4
                denominator = (sh(rj, 2)-sh(ri, 2))*sh(rj/ri, N//3)
                ok &= numerator <= Fraction(6*step**2, N)*(
                    ch(ri, 2*step)**4+ch(rj, 2*step)**4)*denominator
            if N % 12 == 0:
                clean, determinant = clean_bound(N, data)
                ok &= W >= clean >= 0 and determinant >= 0
                if label == "one unsaturated energy":
                    ok &= W > 0 and determinant == 0
                if label == "one saturated energy":
                    ok &= W == 0 and determinant == 0
                if len(data) > 1:
                    ok &= determinant > 0
            else:
                if len(data) > 1:
                    ok &= brace > 0
            check(f"complete rational spectral data N={N}: {label}", ok,
                  occupied_absolute_energies=len(data),
                  result_sha256=rational_digest((W, p, general, brace)))


def complete_fock_trace(N, t, q, electric):
    """All 64 states, all six modes, and both thermal orientations."""
    Z = Fraction()
    c1 = c2 = e1 = e2 = Fraction()
    states = list(itertools.product((0, 1), repeat=6))
    for state in states:
        full = Fraction(1)
        for rate, occupation in zip(q, state):
            full *= rate**(-N*occupation)
        Z += full
        for mode in range(6):
            spectator = Fraction(1)
            for other in range(6):
                if other != mode:
                    spectator *= q[other]**(-N*state[other])
            if state[mode]:
                reverse = spectator*q[mode]**(-(N-t))
                c1 += reverse
                c2 += reverse
                e1 += electric[mode]*reverse
                e2 += electric[mode]*reverse
            else:
                forward = spectator*q[mode]**(-t)
                c1 -= forward
                c2 += forward
                e1 -= electric[mode]*forward
                e2 += electric[mode]*forward
    factor = N**3*Z
    return Z, (c1/factor, c2/factor), (e1/factor, e2/factor)


def full_fock_controls():
    N = 36
    q = [Fraction(4)]*4+[Fraction(9)]*2
    electric = [Fraction(2, 3)]*4+[Fraction(9, 32)]*2
    data = [
        (Fraction(2), -Fraction(8)*Fraction(4)**(-N//2)/
         (N**3*(1+Fraction(4)**(-N))),
         Fraction(8)*Fraction(4)**(-N//2)/(N**3*(1+Fraction(4)**(-N)))),
        (Fraction(3), -Fraction(4)*Fraction(9)**(-N//2)/
         (N**3*(1+Fraction(9)**(-N))),
         Fraction(4)*Fraction(9)**(-N//2)/(N**3*(1+Fraction(9)**(-N)))),
    ]
    times = sorted({N//6, N//3-1, N//3, N//3+1, 5*N//12, N//2})
    exact = {}
    expected_Z = (1+Fraction(4)**(-N))**4*(1+Fraction(9)**(-N))**2
    for t in times:
        Z, c, e = complete_fock_trace(N, t, q, electric)
        assert Z == expected_Z and c == channels(N, data, t)
        exact[t] = (c, e)
    check("all 64 Fock states and six modes at every required time", True,
          states=64, modes=6, temporal_orientations=2, times=times)
    t = N//3
    c1, c2 = exact[t][0]
    dc1, dc2 = differences(N, data, t)
    de1 = (exact[t+1][1][0]-exact[t-1][1][0])/2
    de2 = (exact[t+1][1][1]-exact[t-1][1][1])/2
    tau1, tau2 = de2, de1
    s1, s2 = dc2-2*tau1, dc1-2*tau2
    delta, numerator = c1*tau2-c2*tau1, s2*tau1-s1*tau2
    lower, determinant = clean_bound(N, data)
    W = wronskian(N, data, t)
    check("strict shape does not force the mixed determinant",
          determinant > 0 and W >= lower > 0 and delta == 0
          and tau1 < 0 and tau2 > 0 and numerator > 0,
          electric_weights=["2/3"]*4+["9/32"]*2,
          magnetic_weights=["1/3"]*4+["23/32"]*2)
    check("off-root negative control fails the sufficient smallness test",
          numerator**2*(c1*c1+c2*c2) >
          (lower/2)**2*(tau1*tau1+tau2*tau2))
    tau1, tau2 = dc2/2, dc1/2
    delta = c1*tau2-c2*tau1
    check("complete numerator-zero auxiliary control admits the root bound",
          delta == W/2 and delta >= lower/2 > 0
          and (dc1-2*tau2)*tau1-(dc2-2*tau1)*tau2 == 0)


def run():
    sources = []
    for name, (blob, digest) in PINS.items():
        raw = (ROOT/"inputs"/name).read_bytes()
        actual_blob = hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
        check("immutable source: "+name,
              actual_blob == blob and hashlib.sha256(raw).hexdigest() == digest)
        sources.append({"file": "inputs/"+name, "commit": HEAD,
                        "repository_path":
                        "n1/research/cliff40_20261126/15/b08_critical_control/signal/"
                        +("sources/" if name != "full_electric_wronskian_control.md" else "")
                        +name, "git_blob": blob, "sha256": digest, "bytes": len(raw)})
    symbolic_checks()
    spectral_checks()
    full_fock_controls()
    return {
        "date": "2026-11-28", "timezone": "Asia/Shanghai",
        "human_operator": "Li Botao",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/normalization",
        "input_commit": HEAD,
        "scope": "Exact scalar identities and complete auxiliary traces; no original Wilson gauge evaluation, physical critical-domain margin, or score claim.",
        "proof_sha256": hashlib.sha256((ROOT/"four_time_conditioning.md").read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "sources": sources, "grouped_checks": len(checks), "checks": checks,
    }


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = run()
    path = ROOT/"four_time_conditioning_certificate.json"
    rendered = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        path.write_text(rendered)
        print(f"Wrote {path.name}: {len(checks)} exact grouped checks passed.")
    else:
        assert path.read_text() == rendered, "certificate changed"
        print(f"Passed {len(checks)} exact grouped checks; certificate unchanged.")


if __name__ == "__main__":
    main()
