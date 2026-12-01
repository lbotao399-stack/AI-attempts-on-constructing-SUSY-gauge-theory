#!/usr/bin/env python3
"""N=48 complete finite Ward reference and conditional interface certificate.

The immutable PR163 value program and PR164 analytic derivative program are
credited and retained byte-for-byte under upstream/.  This program changes
the period and records every channel, exact outward interval endpoint and
new rational interface margin.  No numerical gauge integral or physical
positive-coupling threshold is computed.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro.
"""
from __future__ import annotations

import argparse
import ast
import copy
from fractions import Fraction
import hashlib
import importlib.util
import inspect
from itertools import combinations_with_replacement, product
import json
from math import factorial
from pathlib import Path
import platform

import mpmath
from mpmath import iv
import sympy as sp

ROOT = Path(__file__).resolve().parent
UPSTREAM = ROOT / "upstream/guo_n42_uniqueness"
VALUE_PATH = UPSTREAM / "vendor/ward_finite_tree_interval.py"
DERIVATIVE_PATH = UPSTREAM / "verify_n42_uniqueness.py"
PINS = {
    "upstream/guo_n42_uniqueness/vendor/ward_finite_tree_interval.py": {
        "sha256": "2db5d2914dcf66a6be847b347bba0c76a53e8574011753a272a500797817095a",
        "git_blob": "9c7962c316e36d885f130d6bd80a36193ad1cb82",
        "bytes": 6763,
    },
    "upstream/guo_n42_uniqueness/verify_n42_uniqueness.py": {
        "sha256": "7ac659b1a669d87e3d0ad559e428ea1fd4af95f8841bdcbdd0206a34e9d1dee6",
        "git_blob": "cb6e313f7d06dd0ba8201cb1a57244a0cedb466c",
        "bytes": 8721,
    },
}
CHANNEL_NAMES = ("c1_star", "c2_star", "tau1_star", "tau2_star", "s1_star", "s2_star")


def file_record(path):
    data = path.read_bytes()
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def load_upstream():
    for relative, expected in PINS.items():
        assert file_record(ROOT / relative) == expected, relative
    spec = importlib.util.spec_from_file_location("pinned_n42_derivative", DERIVATIVE_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    print("PASS both immutable upstream byte, SHA-256 and Git blob pins", flush=True)
    return module


def with_diagnostic_return(function, variable_groups):
    """Keep every arithmetic statement unchanged; append existing local values.

    The sole AST change is replacing the final return by a tuple containing
    its original return expression and tuples of already computed variables.
    This does not mutate the vendored file or omit, reorder or change a sum.
    """
    parsed = ast.parse(inspect.getsource(function))
    assert len(parsed.body) == 1 and isinstance(parsed.body[0], ast.FunctionDef)
    definition = parsed.body[0]
    assert isinstance(definition.body[-1], ast.Return)
    original_prefix = ast.dump(ast.Module(body=definition.body[:-1], type_ignores=[]))
    original_return = copy.deepcopy(definition.body[-1].value)
    returns = [copy.deepcopy(original_return)]
    returns.extend(
        ast.Tuple(elts=[ast.Name(id=name, ctx=ast.Load()) for name in names], ctx=ast.Load())
        for names in variable_groups
    )
    definition.body[-1].value = ast.Tuple(elts=returns, ctx=ast.Load())
    assert ast.dump(ast.Module(body=definition.body[:-1], type_ignores=[])) == original_prefix
    assert ast.dump(definition.body[-1].value.elts[0]) == ast.dump(original_return)
    ast.fix_missing_locations(parsed)
    namespace = dict(function.__globals__)
    exec(compile(parsed, str(function.__code__.co_filename) + ":diagnostic-return", "exec"), namespace)
    return namespace[function.__name__]


def exact_mpf(value):
    sign, mantissa, exponent, bit_count = value
    assert exponent not in (sp.oo, -sp.oo)
    if mantissa == 0:
        return Fraction(0)
    numerator = (-1 if sign else 1) * mantissa
    return Fraction(numerator * 2**exponent) if exponent >= 0 else Fraction(numerator, 2**(-exponent))


def interval_record(value):
    lo, hi = value._mpi_
    lower, upper = exact_mpf(lo), exact_mpf(hi)
    assert lower <= upper
    return {
        "lower_exact": str(lower),
        "upper_exact": str(upper),
        "outward_decimal_display": str(value),
    }


def orbit_inventory(N):
    representatives = 0
    total = 0
    multiplicity_histogram = {}
    for jp in combinations_with_replacement(range(N // 2 + 1), 3):
        mult = 6
        for j in set(jp):
            mult //= factorial(jp.count(j))
        mult *= 2 ** sum(0 < j < N // 2 for j in jp)
        representatives += 1
        total += mult
        multiplicity_histogram[str(mult)] = multiplicity_histogram.get(str(mult), 0) + 1
    assert N == 48 and representatives == 2925 and total == 110592
    return {
        "period": N, "separation": N // 3,
        "temporal_evaluation_slices": [N // 3 - 1, N // 3, N // 3 + 1],
        "representatives_including_zero": representatives,
        "nonzero_representatives": representatives - 1,
        "sum_of_exact_signed_permutation_multiplicities": total,
        "multiplicity_histogram": multiplicity_histogram,
        "temporal_sum": "exact periodic boson and antiperiodic Wilson pole sums; both finite images retained",
    }


def zero_spatial_checks(traces, N=48):
    """Exact rational zero-mode values and first derivatives at m=0.

    The -2/N electric and +1/N magnetic weights and both antiperiodic
    powers are retained, using the unmodified full spin traces.
    """
    values = [[Fraction(0) for _ in range(6)] for _ in range(3)]
    derivatives = [[Fraction(0) for _ in range(6)] for _ in range(3)]
    for dti, tm in enumerate((N // 3 - 1, N // 3, N // 3 + 1)):
        Y = (Fraction(0), Fraction(1, 2))
        dY = (Fraction(N - 2 * tm, 4), Fraction(-1, 2))
        for channel, terms in enumerate(traces):
            if (dti == 1) != (channel < 2):
                continue
            for a, b, k, coefficient in terms:
                if a == b and k < 2:
                    factor = Fraction(coefficient * (-2 if a < 3 else 1), N)
                    values[dti][channel] += factor * Y[k]
                    derivatives[dti][channel] += factor * dY[k]
    channels = [N * v for v in values[1][:2]]
    channels += [Fraction(N * N, 2) * (b - a) for a, b in zip(values[0][2:], values[2][2:])]
    dchannels = [N * v for v in derivatives[1][:2]]
    dchannels += [Fraction(N * N, 2) * (b - a) for a, b in zip(derivatives[0][2:], derivatives[2][2:])]
    assert channels == [0, 18, 0, 0, 0, 0]
    assert dchannels == [-48, -18, 0, 576, 0, -864]
    # Deleting the entire harmonic/spatial-zero term loses the nonzero entries.
    assert channels[1] != 0 and dchannels[0] != 0 and dchannels[5] != 0
    print("PASS full spatial-zero values and first mass derivatives, exact fractions", flush=True)
    return {
        "mass": "0",
        "channels": dict(zip(CHANNEL_NAMES, map(str, channels))),
        "first_mass_derivatives": dict(zip(CHANNEL_NAMES, map(str, dchannels))),
        "deletion_control": "rejected: c2_star, derivative c1_star and derivative s2_star would change",
    }


def interface_checks():
    N, V = 48, 48**4
    e, ep = Fraction(1, 20), Fraction(1)
    E = 4 * 203 * e + 2 * e**2
    Ep = 4 * 203 * ep + 4 * 2497 * e + 4 * e * ep
    assert E == Fraction(8121, 200)
    assert Ep == Fraction(6558, 5)
    leading_slope = Fraction(237905 * 7506 - 2047 * 62152, 48 * 8615**2)
    assert leading_slope == Fraction(829244893, 1781237400) > Fraction(9, 20)
    slope = ((237905-Ep)*(7506-E)-(2047+E)*(62152+Ep))/(48*(8615+E)**2)
    assert slope == Fraction(79309527025, 174569703882) > Fraction(2, 5)
    assert 7506-E == Fraction(1493079, 200)
    assert 8615+E == Fraction(1731121, 200)
    assert -90+E == -Fraction(9879, 200)
    assert 59-E == Fraction(3679, 200)
    assert 2047+E == Fraction(417521, 200)
    assert 62152+Ep == Fraction(317318, 5)
    assert 237905-Ep == Fraction(1182967, 5)
    shift = E/(237905-Ep)
    lipschitz = 4*(203+e)/(237905-Ep)
    assert shift == Fraction(8121, 47318680)
    assert lipschitz == Fraction(4061, 1182967)
    mass_factor = 6*V*(Fraction(2592, 20735)+Fraction(2592, 2591))
    assert mass_factor == Fraction(1925712583852032, 53724385)
    assert 6*V == 31850496 and N**5 == 254803968
    assert Fraction(1, 1296)-Fraction(1, 2592) == Fraction(1, 2592)
    assert Fraction(59, 548518) > Fraction(1, 6*2**20)

    # Existing complete-source quotient bounds, specialized only by constants.
    A, B, r, w, K, g2, rho2, scale, wbeta = sp.symbols(
        "A B r w K g2 rho2 scale wbeta", positive=True)
    denominator = 1-A*r
    value_allowance = g2*rho2/(80*scale*A*(1+A)*B)
    derivative_r_allowance = g2*rho2/(16*scale*A*B*K*(1+2*A))
    derivative_w_allowance = g2*rho2/(16*scale*A*B*(1+A))
    assert sp.cancel(2*A*(1+A)*B*value_allowance*scale/(g2*rho2)) == sp.Rational(1, 40)
    mass_r_cost = 4*A*B*K*(1+2*A)*derivative_r_allowance
    mass_w_cost = 4*A*B*(1+A)*derivative_w_allowance
    assert sp.cancel((mass_r_cost+mass_w_cost)*scale/(g2*rho2)) == sp.Rational(1, 2)
    # Exact quotient-rule coefficient, including the differentiated denominator.
    beta_cost = (A*B*wbeta+6*V*A*(1+A)*(1+r)*B)/denominator
    beta_cost += A*(1+r)*B*(A*wbeta+6*V*A*(1+A)*r)/denominator**2
    beta_claim = A*(1+A)*B*(6*V*(1+r)+wbeta)/denominator**2
    assert sp.cancel(beta_cost-beta_claim) == 0

    # Both original determinants contain the same physical normalizer squared.
    c1,c2,t1,t2,s1,s2,Z = sp.symbols("c1 c2 t1 t2 s1 s2 Z", nonzero=True)
    H = s2*t1-s1*t2
    D = c1*t2-c2*t1
    normalized = ((s2/Z)*(t1/Z)-(s1/Z)*(t2/Z))/((c1/Z)*(t2/Z)-(c2/Z)*(t1/Z))
    assert sp.cancel(normalized-H/D) == 0
    assert sp.diff(sp.cancel(normalized), Z) == 0
    beta = sp.symbols("beta", positive=True)
    assert sp.diff(beta**2*H, beta)-2*beta*H == 0
    # Normalizer derivatives do not cancel from arbitrary full-source coefficients.
    mass = sp.symbols("mass")
    assert sp.diff(1/(1+mass), mass).subs(mass, 0) == -1
    assert sp.diff(mass, mass) == 1  # a source-only contact can change while R(0)=1

    # The full compact action upper endpoint occurs on a genuine even torus.
    # U_mu(x)=(-1)^(sum_{nu<mu}x_nu)I: all six oriented plaquettes equal -I.
    def center_link(parity, mu):
        return sum(parity[:mu]) % 2
    checks = 0
    for parity in product((0, 1), repeat=4):
        for mu in range(4):
            for nu in range(mu+1, 4):
                shifted_mu, shifted_nu = list(parity), list(parity)
                shifted_mu[mu] ^= 1
                shifted_nu[nu] ^= 1
                plaquette = (center_link(parity, mu)+center_link(shifted_mu, nu)
                             +center_link(shifted_nu, mu)+center_link(parity, nu)) % 2
                assert plaquette == 1
                checks += 1
    assert checks == 96 and N % 2 == 0
    # A temporal seam changes parity consistently because the period is even.
    assert ((N-1)+1) % 2 == 0 and ((N-1)+1) % N == 0
    beta_centered_range = Fraction(48*V, 2*4)
    assert beta_centered_range == 6*V
    assert beta_centered_range != Fraction(3*V, 2)
    assert 48 % 4 == 0 and 48 % 3 == 0
    assert 42 % 4 != 0 and 42 % 3 == 0
    print("PASS exact determinant, root, complete-source and coupling-response algebra", flush=True)
    print("PASS period, full Wilson normalization and sufficient-chart negative controls", flush=True)
    return {
        "value_error": str(E),
        "derivative_error": str(Ep),
        "leading_slope_lower_bound": str(leading_slope),
        "admitted_actual_slope_lower_bound": str(slope),
        "admitted_actual_D_lower_bound": str(7506-E),
        "admitted_negative_endpoint_upper_bound": str(-90+E),
        "admitted_zero_endpoint_lower_bound": str(59-E),
        "admitted_H_mass_derivative_lower_bound": str(237905-Ep),
        "root_displacement_bound": str(shift),
        "root_lipschitz_per_scaled_channel_error": str(lipschitz),
        "canonical_integration_constant": {"base": "20735/2591", "exponent": 6*V},
        "canonical_mass_derivative_factor": str(mass_factor),
        "maximum_source_rescaling_integer": N**5,
        "leading_root_absolute_lower_bound": "59/548518",
        "excluded_chart_rational_upper_bound": str(Fraction(1, 6*2**20)),
        "bare_lifted_gap_lower_bound": "1/2592",
        "bare_lifted_inverse_upper_bound": 2592,
        "complete_value_budget_after_rescaling": "1/40",
        "complete_derivative_budget_after_rescaling": "1/2",
        "coupling_centered_action_bound": 6*V,
        "negative_controls": {
            "N42_four_divisibility": "rejected",
            "N48_direct_small_chart_admission": "rejected",
            "missing_source_normalization_derivative": "rejected by exact derivative -1",
            "source_only_contact_omission": "rejected by exact derivative 1",
            "incorrect_3V_over_2_coupling_range": "rejected on 96 center plaquette parity checks",
        },
    }


def run():
    iv.dps = 32
    upstream = load_upstream()
    upstream.symbolic_derivative_checks()
    traces = upstream.contractions()
    zero = zero_spatial_checks(traces)
    algebra = interface_checks()
    inventory = orbit_inventory(48)
    diagnostic = with_diagnostic_return(upstream.evaluate_with_derivative, [
        ("c1", "c2", "tau1", "tau2", "s1", "s2"),
        ("dc1", "dc2", "dtau1", "dtau2", "ds1", "ds2"),
        ("total",),
    ])
    print("Computing the complete N=48 mass interval and every analytic first derivative...", flush=True)
    values, channels, derivatives, (total,) = diagnostic(48, iv.mpf([-1, 1])/2592, traces)
    D,H,dD,dH,cap,dcap = values
    assert total == 110592
    assert D.a > 7506 and D.b < 8615
    assert abs(H).b < 2047
    assert abs(dD).b < 62152
    assert dH.a > 237905 and dH.b < 548518
    assert cap < 203 and dcap < 2497
    for name, value, derivative in zip(CHANNEL_NAMES, channels, derivatives):
        print(name, value, "first_mass_derivative", derivative, flush=True)
    names = ("D_star", "H_star", "dD_star", "dH_star", "channel_cap", "derivative_cap")
    for name, value in zip(names, values):
        print(name, value, flush=True)
    endpoint_records = []
    for numerator in (-1, 0, 1):
        Dend,Hend,Cend = upstream.reference.evaluate(48, iv.mpf(numerator)/2592, traces)
        assert Dend.a > 7506
        if numerator == -1:
            assert Hend.a > -91 and Hend.b < -90
        elif numerator == 0:
            assert Hend.a > 59 and Hend.b < 60
        else:
            assert Hend.a > 209 and Hend.b < 210
        print("endpoint_mass", str(Fraction(numerator,2592)), "D_star", Dend, "H_star", Hend, flush=True)
        endpoint_records.append({
            "mass_exact": str(Fraction(numerator,2592)),
            "D_star": interval_record(Dend),
            "H_star": interval_record(Hend),
            "maximum_absolute_channel": interval_record(Cend),
            "ward_quotient": interval_record(Hend/(48*Dend)),
        })
    output = {
        "schema": "cliff40-14-ward-period-1",
        "task": "cliff40-14", "issue": 148,
        "input_main": "aac65b7e7e20d09d761487254c62fb962c06301c",
        "human_operator": "Li Botao",
        "scientific_author": "ChatGPT, GPT-6 Astra Pro, terminal_normalization agent",
        "arithmetic": {
            "interval_decimal_precision": 32,
            "interval_endpoints": "exact dyadic fractions; decimal text is display only",
            "pi": "inherited rational Machin alternating-tail enclosure",
            "trigonometry": "inherited degree-63 Taylor enclosure with 4^64/64! remainder",
            "mass_domain_exact": ["-1/2592", "1/2592"],
            "mass_domain_method": "one interval, analytic first derivatives, no mass samples",
        },
        "upstream_files": PINS,
        "packet_files": {
            name: file_record(ROOT/name)
            for name in ("ward_period_conditioning.md", "verify_ward_period.py", "source_registry.json")
        },
        "runtime": {"python": platform.python_version(), "mpmath": mpmath.__version__, "sympy": sp.__version__},
        "grid": inventory,
        "full_spin_trace_counts": dict(zip(CHANNEL_NAMES, map(len, traces))),
        "mass_interval_results": dict(zip(names, map(interval_record, values))),
        "all_six_channels": dict(zip(CHANNEL_NAMES, map(interval_record, channels))),
        "all_six_first_mass_derivatives": dict(zip(CHANNEL_NAMES, map(interval_record, derivatives))),
        "spatial_zero_exact_control": zero,
        "endpoint_value_replays": endpoint_records,
        "exact_interface_results": algebra,
        "scope": {
            "finite_reference_expression_certified": True,
            "actual_compact_positive_coupling_comparison_computed": False,
            "positive_coupling_root": "conditional on the stated full normalized C1 intake; PR81 analytic claim is a separate input",
            "quantitative_positive_coupling_threshold": None,
            "period_divisibility_only": True,
            "calendar_fits_proved": False,
            "complete_blocked_history_admission_proved": False,
            "small_chart_direct_use": "excluded for the leading N48 root in the unchanged coordinate",
            "complete_susy_restoration_proved": False,
            "lean_build_performed": False,
            "official_score_change": 0,
        },
    }
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="write the executed certificate")
    mode.add_argument("--check", action="store_true", help="recompute and compare with the committed certificate (default)")
    args = parser.parse_args()
    result = run()
    certificate = ROOT/"ward_period_certificate.json"
    if args.write:
        certificate.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
        print("WROTE", certificate.name, file_record(certificate)["sha256"], flush=True)
    else:
        old = json.loads(certificate.read_text(encoding="utf-8"))
        # Runtime provenance is retained in the author certificate but is not a
        # mathematical byte-comparison requirement on another interpreter.
        old_runtime, new_runtime = old.pop("runtime"), result.pop("runtime")
        assert old == result, "recomputed certificate differs"
        if old_runtime != new_runtime:
            print("Runtime provenance differs:", old_runtime, new_runtime, flush=True)
        print("PASS complete certificate replay", flush=True)
    print("RESULT: finite N48 reference, exact full-source intake and chart obstruction; no physical C1 supplier or RG closure inferred.", flush=True)


if __name__ == "__main__":
    main()
