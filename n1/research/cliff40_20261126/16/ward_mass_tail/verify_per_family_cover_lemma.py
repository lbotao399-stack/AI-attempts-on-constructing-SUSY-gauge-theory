#!/usr/bin/env python3
"""Exact finite checks for per_family_cover_lemma.md.

Standard library only. Run as
    python3 -I -B verify_per_family_cover_lemma.py --check
Checks: pinned source identities and every cited anchor line; the constant
chains (P4)-(P5), (L4)-(L5) and [W] (1), (2), (9), (10), (14); the support
inequality (P7); the periodization identity (P8) on finite cycles with both
seam signs; the whole-output control (C1). These are finite checks; the
analytic statement is the Markdown proof.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]

SOURCES = {
    "W": ("n1/research/cliff40_20261126/16/ward_mass_tail/ward_mass_tail.md",
          "b76074cd08556c933ce9cc989f2ac9df7c6b0726",
          "c47dbce24454e494b38bf2dea5b3554cf54646405a51afa2aa11f53e7b5b846b"),
    "RR": ("n1/research/cliff40_20261126/16/ward_mass_tail/upstream/remainder_response.md",
           "f11ad5cdfbdfbd51ac6608750f39a60e15b34ca4",
           "60e19e282ff5a25fcc295ae04670febb201cfc13b1dedc50f00fbc8fe3898423"),
    "CT": ("n1/research/stage40_connected_20261124/extraction/cover_templates_and_bulk_jets.md",
           "3ff20beb76acd33692f4183f245df5f404adf714",
           "81c4565f2ea9dbc3c71250737c0d224b72f984f2acbfd95be3434da1940e040d"),
    "RB": ("n1/research/stage40_connected_20261124/extraction/complete_reference_budget.md",
           "df080d3215284ae1e0144d6dcb069a76c1ad977f",
           "6983b096a9eddd2fa345a4931e0ba2bf1e7ca17d9cc5db01a831fd88c6d9f9d2"),
    "FO": ("n1/research/stage40_connected_20261124/extraction/full_output_finite_cutoff_extraction.md",
           "3b701c067fb09af299a58fd8208c081eb902c5f2",
           "3ef84c463be370d739b21aef26412a9b0c14f8bbe191482236544132ecc2b219"),
    "FC": ("n1/research/stage40_connected_20261124/extraction/full_covariant_extraction.md",
           "2ff0d75d66f53abe8429c9195b546c42ab13ce0f",
           "20637569cccf2c3aa7f9eea6b9de489fa7ac4c443279cacfd4d4006833e23e79"),
    "CG": ("n1/research/stage40_connected_20261124/extraction/coarse_composition_and_guard_support.md",
           "91c38626dbba505a3e0db6879f51060a846e53a9",
           "184675961e4f395d63ceaaae243eea245b28022e214f4c96bd1ab424275cf533"),
    "GM": ("n1/research/stage40_connected_20261124/extraction/global_compact_majorana_atoms.md",
           "eddbdae4d4d3e2aa7b56d1964631ac7dd843f928",
           "71e537ad6a0a5905b85ff3103af23bfdb96f709c7d811c2ade02b657342a1712"),
    "FG": ("n1/research/stage40_connected_20261124/quartic/finite_collar_gaussian_coefficients.md",
           "1f0e625693f842cdef3f0a2b27ca57b67e67e798",
           "25ab366193bb2c85245a9d5148848317a30eff34add95af3dcfba84fd08bc44f"),
    "FS": ("n1/research/stage40_connected_20261124/compact/complete_coarse_analytic_first_step.md",
           "2a30e6661cc2cf4fd015b340323c1e6dc43bcd1a",
           "2d72ffa5115452185d55bddc58d651ffed883659c31911128124906e9b609a62"),
    "SM": ("n1/research/stage35_followup_20261124/kernel_normalization/curved_stationary_mean.md",
           "ca0630be564dfc587bec61e7a8f518a1cd9f53ad",
           "f0c0f08c82c00cd0249bf51cfccede22768f190e3bcc89769e2ce8860f4c26f8"),
}

# (key, 1-based line, substring that must occur on that line)
ANCHORS = (
    ("W", 33, "`4b<=sigma/2`"),
    ("W", 61, "Here `a` inside the stationary-action constant is its **earlier scalar"),
    ("W", 64, "`L_E` is the single local-staircase Gaussian logarithm bound"),
    ("W", 67, "The admitted first-step theorem gives `g<=1/4` and"),
    ("W", 153, "constant `k(g)V_c`, its stationary gauge action, its single"),
    ("W", 163, r"\frac{C_{\rm comp}\,472716e^{26244a}}{g^2}"),
    ("W", 180, "The gauge part of `gQ` has a factor `g^2`."),
    ("W", 198, "separately to each actual reference family"),
    ("W", 214, r"L/4+2<L/2\qquad(L\ge9)."),
    ("W", 278, r"=24\sum_{\text{six masses}}|\text{coefficient}|^2."),
    ("W", 291, r"162[C_\chi+\epsilon_{\rm guarded}(g)]e^{-bL/4}."),
    ("W", 301, r"\le81[C_\chi+\epsilon_{\rm guarded}(g)]e^{-bL/4}."),
    ("W", 308, r"972[C_\chi+\epsilon_{\rm guarded}(g)]e^{-bL/4}."),
    ("W", 336, r"\frac{16g^2}{r_C}."),
    ("W", 344, r"\frac{49896e^{3b}r_C}{b}."),
    ("W", 356, r"\frac1{4r_C b}."),
    ("W", 373, r"\left(\frac{8g^2}{r_C^2b}+\frac{24948e^{3b}}{b^2}\right)"),
    ("W", 383, "and the mass-map difference (10). This proves (1). Substituting the"),
    ("RR", 62, "The argument applies to any supplied complete analytic interaction,"),
    ("RR", 119, r"r_C=\frac{\min\{\rho,1\}}{24}."),
    ("RR", 197, r"\|gQ_\xi w_b\|\le4g^2h ."),
    ("RR", 201, "Both endpoint fermions and parameters are on the original link support."),
    ("RR", 217, "the complete gauge-variation price `16g^2/r_C`."),
    ("RR", 243, r"\le504t ."),
    ("RR", 268, r"\le6|Y|\,\|\text{atom}\|_{2}."),
    ("RR", 286, "1+8+24=33."),
    ("RR", 317, r"252\cdot6\cdot33\,"),
    ("RR", 325, "Apply the odd product rule to each full atom"),
    ("RR", 334, r"\left[\frac{16g^2}{r_C}"),
    ("RR", 512, "`1/(8s b^j)` times the complete Ward norm."),
    ("RR", 414, r"\epsilon_{\rm guarded}(g)\le\sigma/2."),
    ("RR", 576, r"\ge\frac{81C_{\rm comp}\,472716e^{26244a}}{g^2}."),
    ("CT", 18, "source paths, the compact Haar integral and the local guards. Temporal"),
    ("CT", 22, "The convergent expansion uses five operations on these rules:"),
    ("CT", 25, "Their declared boxes contain all contributing"),
    ("CT", 29, "3. The connected stationary fixed-point expansion and substitution of"),
    ("CT", 67, "The real coercivity and complex accretivity inequalities first hold on"),
    ("CT", 37, "Every finite term has a finite connected declared graph."),
    ("CT", 42, "The coefficient of a fixed graph depends only on that graph"),
    ("CT", 55, "the same finite-graph property. Their explicit constants and `k(g)` are"),
    ("CT", 60, "Choose `b,rho>0` below the common proved domains so the complete output"),
    ("CT", 73, "inequality. Consequently each full finite polynomial block at a specified"),
    ("CT", 79, "For a wrapping finite-covariance active inverse"),
    ("CT", 85, "The inverse, composition and tree estimates use endpoint sums over the"),
    ("CT", 91, "Let `L` be the smallest coarse period."),
    ("CT", 94, "lift. Connected path lifting determines all other lifts."),
    ("CT", 96, "cover. Conversely each such rooted cover graph embeds without an"),
    ("CT", 100, "A polynomial box that wraps belongs to the large-graph tail."),
    ("CT", 101, "path visits at least `L` vertices before closing"),
    ("CT", 108, "Consequently each collection of unmatched rooted terms"),
    ("CT", 112, r"\boxed{2K(g)e^{-bL/4}.}"),
    ("RB", 19, "`Lambda_row,Lambda_root`. All original source reference terms remain"),
    ("RB", 38, r"e^{-\mathcal S_0(u_*;\bar U)/g^2}"),
    ("RB", 40, r"\operatorname{Pf}(CL_*)"),
    ("RB", 42, r"(3\mathbf1-3QG_*Q^\dagger)\chi\right]."),
    ("RB", 92, r"k(g)=732\log g"),
    ("RB", 105, "radius at most `1/960` about a real staircase field."),
    ("RB", 113, r"4+4e^{12/960}<12."),
    ("RB", 131, r"\frac{600}{480^2}+\frac{324000}{480^3}"),
    ("RB", 133, r"=\frac{43}{6144}<1"),
    ("RB", 145, "Assign each of these local atoms its complete one-cell collar"),
    ("RB", 152, r"81(486\cdot12+4)e^{4a\cdot6561}"),
    ("RB", 153, "=472716e^{26244a}."),
    ("RB", 157, "with the strict slot margins of the composition theorem. Its"),
    ("RB", 164, "472716e^{26244a}.}"),
    ("RB", 168, "Its contribution to the logarithm of the physical density is the"),
    ("RB", 285, r"L_f=12e^{4a}|\log\lambda|"),
    ("RB", 298, r"\le\frac12C_{\rm comp}L_f."),
    ("RB", 319, r"C_\chi=72e^{4\beta}"),
    ("RB", 325, "The factor six is exactly `(3/2)*2^2`."),
    ("RB", 339, "`4a_ext<=min{4 beta,a_g}`"),
    ("RB", 343, "The fine-to-coarse conversion of the extraction theorem costs at"),
    ("RB", 411, "There is **no separate stationary Haar term**"),
    ("RB", 424, r"=\operatorname{Tr}I\log32"),
    ("RB", 436, r"L_E=12e^{b_0}\log32"),
    ("RB", 445, "These finite local staircase atoms need no stationary substitution."),
    ("RB", 454, "including `4a_ext<=b_0`"),
    ("RB", 462, r"\epsilon_{\rm guarded}(g)"),
    ("FO", 108, "mass coefficient is `Tr_(spin,color)(Gamma^dagger M(0))/12`."),
    ("FO", 127, r"|\text{each mass coefficient}|\le\epsilon/2"),
    ("FC", 36, "Assume that `V=sum_Y V_Y` is the actual connected-support representation,"),
    ("FC", 47, "from the proved fine-site convention is explicit: map a connected fine"),
    ("FC", 50, "Thus `epsilon=81` times the given"),
    ("CG", 29, "substitute **every connected coefficient of `u_*`, including its"),
    ("CG", 59, r"\min\{\rho/(432V_N),\log2/36\}."),
    ("CG", 135, r"\le s_{\rm aux}/32."),
    ("CG", 139, "at most `3 rho_comp<=s_aux/16`."),
    ("CG", 149, r"64\beta\le\min\{a,a_0\}"),
    ("CG", 157, "A mean coefficient support meets the original"),
    ("CG", 175, "Periodization is bounded by the same sum."),
    ("CG", 183, "`n(1/16)^(n-1)<=1` for every `n>=1`."),
    ("CG", 188, r"C_{\rm comp}=e^{64\beta}\bigl(33^4+12S_{4\beta}\bigr)."),
    ("CG", 209, "`C_comp`. It remains inside the independent forest Haar integral."),
    ("CG", 210, "Identification of copied coarse variables only combines coefficients;"),
    ("CG", 520, "This proof is coefficientwise"),
    ("GM", 101, r"\rho=\frac1{128\cdot2592}"),
    ("GM", 115, "Keep the following explicit constants, chosen before the coupling and"),
    ("GM", 164, "Periodic identification can reduce their cardinality."),
    ("GM", 175, "There are at most `(32n+1)^4` possible final endpoints in a row."),
    ("GM", 203, r"G(U)=T_N(U)\sum_{k=0}^{\infty}(S(U)^N)^k"),
    ("GM", 325, "are at most 216 at (6)"),
    ("FG", 27, r"\operatorname{range}(H_E)\le20"),
    ("FG", 31, "dependence of each entry on staircase coarse links within distance"),
    ("FG", 71, r"\|AB\|_{\rm row}\le\|A\|_{\rm row}\|B\|_{\rm row}"),
    ("FG", 85, "S=I-H_E/32"),
    ("FG", 103, "V_0&=(80N_0+83)^4"),
    ("FG", 115, "its support weight is at most `4/3`. Its endpoint count is at most"),
    ("FS", 62, "with the exact frozen-chart choice `C_*(z)=C_E(0)` and `d_H=0`."),
    ("FS", 64, "constant covariance tail. All physical positive coarse-degree Hessian"),
    ("FS", 192, "For the centered scalar perturbation let `L_E` be the coefficient of"),
    ("FS", 344, r"E_{\rm full}\le S_\sigma"),
    ("FS", 346, r"\le\sigma/2."),
    ("FS", 353, "the actual normalized compact block logarithm, uniform over"),
    ("FS", 354, "the allowed real coarse centers and volumes."),
    ("FS", 357, "The explicit external reference is the full mean action, `det(H_E(0))^(-1/2)`,"),
    ("SM", 299, "For this paragraph require a representation of `H_0^{-1}` as a convergent"),
    ("SM", 336, "identical contraction proof now takes place in the Banach space of"),
    ("SM", 337, "anchored connected coefficient families. A nonlinear vertex joins its"),
    ("SM", 338, "an inverse coefficient"),
    ("SM", 346, r"\|u_*\|_{\rm connected,\,a}"),
)


def check_sources():
    texts = {}
    for key, (path, blob, sha) in SOURCES.items():
        data = (REPO / path).read_bytes()
        git = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        assert git == blob, (key, path, git)
        assert hashlib.sha256(data).hexdigest() == sha, (key, path)
        texts[key] = data.decode("utf-8").split("\n")
    for key, line, needle in ANCHORS:
        assert needle in texts[key][line - 1], (key, line, needle)
    return {"files": len(SOURCES), "anchor_lines": len(ANCHORS)}


SAMPLES = (
    # rC, b, E3=e^{3b}, X0=C_comp*472716*e^{26244a}, LE, CLf=C_comp*L_f, Cchi, sigma
    (F(1, 24), F(1, 100), F(103, 100), F(10**9), F(7, 2), F(11, 3), F(13, 5), F(1, 7)),
    (F(1, 48), F(1, 2000), F(1003, 1000), F(3 * 10**12), F(29), F(31, 2), F(97), F(1, 3)),
    (F(1, 24 * 960), F(3, 7), F(5, 2), F(17, 4), F(1, 9), F(2, 11), F(5, 13), F(2)),
)


def family_terms(rC, b, E3, X0, LE, CLf, Cchi, eps, g2):
    K = {"S": 81 * X0 / g2, "E": F(81, 2) * LE, "P": F(81, 2) * CLf,
         "X": 81 * Cchi, "G": 81 * eps}
    Pg = 16 * g2 / rC
    Pr = 49896 * E3 * rC / b
    R1 = 1 / (4 * rC * b)
    P = {"S": Pg, "E": Pg, "P": Pg, "X": Pg + Pr, "G": Pg + Pr}
    return K, P, R1, Pg, Pr


def W1(rC, b, E3, X0, LE, CLf, Cchi, eps, g2):
    return 81 * ((12 + 8 * g2 / (rC**2 * b) + 24948 * E3 / b**2) * (Cchi + eps)
                 + 8 / (rC**2 * b) * (X0 + g2 / 2 * (LE + CLf)))


def W2(rC, b, E3, X0, LE, CLf, Cchi, sigma):
    return 81 * ((12 + F(1, 2) / (rC**2 * b) + 24948 * E3 / b**2) * (Cchi + sigma / 2)
                 + 8 * X0 / (rC**2 * b) + (LE + CLf) / (4 * rC**2 * b))


def W14(rC, b, E3, X0, LE, CLf, Cchi, eps, g2):
    return 81 * ((8 * g2 / (rC**2 * b) + 24948 * E3 / b**2) * (Cchi + eps)
                 + 8 / (rC**2 * b) * (X0 + g2 / 2 * (LE + CLf)))


def check_constants():
    # (P4): stationary primitive budget, RB (6)-(8).
    assert 486 * 12 + 4 == 5836 and 81 * 5836 == 472716
    assert 81 * 81 == 6561 and 4 * 6561 == 26244
    kernel = F(600, 480**2) + F(324000, 480**3) + F(5400, 16 * 480**2)
    assert kernel == F(43, 6144) and kernel < 1
    assert F(12, 960) == F(1, 80)
    assert 4 + 4 * F(80, 79) < 12  # e^{1/80} <= 1/(1-1/80) = 80/79
    # R_S slot margins: s_aux <= rho_Maj/(432 V_N), V_N >= 1, rho_Maj = 1/(128*2592).
    rho_maj = F(1, 128 * 2592)
    assert rho_maj == F(1, 331776) and rho_maj / 432 < F(1, 960)
    assert F(1, 32) < F(1, 16)
    assert all(n * F(1, 16) ** (n - 1) <= 1 for n in range(1, 257))
    # R_X: C_chi factors and the rooted product rule FG (3).
    assert F(3, 2) * 2**2 == 6 and 3 * 24 == 72
    for row, root in ((F(5, 3), F(7, 2)), (F(10**6), F(3)), (F(1, 9), F(1, 11))):
        assert 216 * row * 216 + 216 * root * 216 + 216 * row * 216 == 216**2 * (2 * row + root)
    # (P5): prices.
    assert 4 * 2 * 2 == 16
    assert 1 + 8 + 24 == 33 and F(504, 2) == 252 and 252 * 6 * 33 == 49896
    results = []
    for rC, b, E3, X0, LE, CLf, Cchi, sigma in SAMPLES:
        assert 1 / (8 * (rC / 2) * b) == 1 / (4 * rC * b)
        for g2 in (F(1, 16), F(1, 100), F(1, 10**6)):
            for eps in (sigma / 2, sigma / 5, F(0)):
                args = (rC, b, E3, X0, LE, CLf, Cchi, eps, g2)
                K, P, R1, Pg, Pr = family_terms(*args)
                assert 2 * R1 * Pg == 8 * g2 / (rC**2 * b)
                assert 2 * R1 * Pr == 24948 * E3 / b**2
                assert g2 * K["S"] == 81 * X0
                # (L4), first line: per-family sum equals [W] (14).
                lhs14 = sum(2 * R1 * P[f] * K[f] for f in K)
                assert lhs14 == W14(*args)
                # (L4), second line: [W] (9); then (10), (1).
                lhs9 = 2 * (F(1, 2) * K["X"] + F(1, 2) * K["G"])
                assert lhs9 == 81 * (Cchi + eps)
                assert 2 * 81 == 162 and F(162, 2) == 81
                assert 12**2 == 24 * 6 and 12 * 81 == 972
                assert W1(*args) == W14(*args) + 972 * (Cchi + eps)
                # [W] (2) from (1) under g^2 <= 1/16, eps <= sigma/2.
                bound = W2(rC, b, E3, X0, LE, CLf, Cchi, sigma)
                assert W1(*args) <= bound
                if g2 == F(1, 16) and eps == sigma / 2:
                    assert W1(*args) == bound
                # (L5): K_S enters only through a coupling-independent product.
                assert 2 * R1 * Pg * K["S"] == 648 * X0 / (rC**2 * b)
                # (C1): whole-output pricing carries g^{-2}.
                c1 = 2 * R1 * Pr * K["S"]
                assert c1 == 81 * 24948 * E3 * X0 / (g2 * b**2)
                results.append(c1 * g2)
    assert len(set(results)) == len(SAMPLES)

    def c1(g2):
        K, P, R1, Pg, Pr = family_terms(*SAMPLES[0][:7], F(0), g2)
        return 2 * R1 * Pr * K["S"]

    g_ratio = c1(F(1, 1600)) / c1(F(1, 16))
    assert g_ratio == 100
    return {"472716": 81 * 5836, "26244": 4 * 6561, "kernel_majorant": str(kernel),
            "C_comp_product_constant_L5": 648, "W10_factor": 972,
            "C1_ratio_g2_1_over_1600_vs_1_over_16": int(g_ratio)}


def check_support_inequality():
    # (P7): d = ceil(L/4); 2d < L; d+1 > L/4; L/4+2 < L/2 for L >= 9.
    for L in range(9, 4097):
        d = -(-L // 4)
        assert 2 * d < L and 2 * d + 1 <= L
        assert 4 * (d + 1) > L
        assert 2 * (d + 1) * 4 >= L  # 2b|Gamma| >= bL/4
        assert F(L, 4) + 2 < F(L, 2)
    assert not (F(8, 4) + 2 < F(8, 2))
    return {"periods_checked": [9, 4096]}


def cycle_entry(x, L):
    u = x % L
    return F(u + 1, 7), F(2 * u + 3, 11), F(-(u + 2), 13)  # diagonal, forward, backward


def check_periodization():
    # (P8) on Z/L versus Z, nearest-neighbour matrix, seam sign +1 or -1.
    cases = 0
    for L in (9, 10, 11, 12):
        for sign in (1, -1):
            torus = [[F(0)] * L for _ in range(L)]
            for x in range(L):
                dg, fw, bw = cycle_entry(x, L)
                torus[x][x] += dg
                torus[x][(x + 1) % L] += fw * (sign if x == L - 1 else 1)
                torus[x][(x - 1) % L] += bw * (sign if x == 0 else 1)
            for x in range(L):
                tvec = [F(0)] * L
                tvec[x] = F(1)
                cvec = {x: F(1)}
                for n in range(1, 2 * L + 4):
                    tvec = [sum(tvec[u] * torus[u][y] for u in range(L)) for y in range(L)]
                    new = {}
                    for u, value in cvec.items():
                        dg, fw, bw = cycle_entry(u, L)
                        new[u] = new.get(u, F(0)) + value * dg
                        new[u + 1] = new.get(u + 1, F(0)) + value * fw
                        new[u - 1] = new.get(u - 1, F(0)) + value * bw
                    cvec = new
                    for y in range(L):
                        folded = F(0)
                        for v, value in cvec.items():
                            if (v - y) % L == 0:
                                w = (v - y) // L
                                folded += value * (sign ** abs(w))
                        assert tvec[y] == folded, (L, sign, x, n, y)
                        cases += 1
                    winding = sum(value for v, value in cvec.items() if v != x and (v - x) % L == 0)
                    if n < L:
                        assert winding == 0
                    if n == L:
                        assert cvec[x + L] != 0 and cvec[x - L] != 0
    return {"periodization_entries": cases, "first_winding_length": "L"}


def run():
    return {
        "sources": check_sources(),
        "constants": check_constants(),
        "support_inequality": check_support_inequality(),
        "periodization": check_periodization(),
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true",
                        help="run every assertion and report pass/fail")
    args = parser.parse_args(argv)
    summary = run()
    if args.check:
        print("per_family_cover_lemma: all checks passed")
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
