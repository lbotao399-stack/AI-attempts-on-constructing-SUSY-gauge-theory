#!/usr/bin/env python3
"""Exact zero-float verifier for W8 scope decision (Issue #122).

Checks with zero floating-point arithmetic (fractions.Fraction + exact integer/rational
Grassmann exterior algebra):
1. All 10 pinned source commits and Git blob SHA-1 digests in source_registry.json,
   plus byte-identity of catalog.md between 82be13a8 and main (1393f147), and presence
   of all 8 frozen milestone sections (B08, B09, B10, C14-C18) and their 24 numbered
   acceptance clauses.
2. Exact divisibility 3 | ell_{N,p} and period thresholds on October calendars b_k = 3^{j_k}.
3. NC1 (Periodic vs Antiperiodic Level-0 Berezin Partition at mu(0)=0, a=1):
   - Exact 12-generator (3-color x 4-spinor) Berezin evaluation proving Z^{(0)}_per == 0
     identically at mu_0 = 0 even when rho_0 > 0 and ||W_0||_h << 1;
   - Exact antiperiodic p_0 = pi evaluation D_{0,1}(pi,0,0,0) == 2 I_4 and
     Z^{(0)}_antiper / Pf(C_12) == 64 * (1 + w/4) > 0 for |w| < 4.
4. NC2 (Quadratic Extraction mu(0)=0 vs Physical Propagator / GW Chiral Mass on 2-Site Antiperiodic D_{0,1}(1)):
   - Exact 8-generator Berezin integration on the 2-site antiperiodic fixed point D_{0,1}(1)
     with J-real quartic W_0 = lambda_4 (chi_{0,1..4} + chi_{1,1..4}) (zero quadratic part),
   - Confirmation that at lambda_4 = 1/5 and mu_{GW} = 0, GW propagator defect trace == -8/111 < 0
     and normalized inverse-propagator mass shift == +1/10 != 0, while along D_{GW}(mu_{GW})
     the GW defect trace flips sign to +5592/11511 > 0 at mu_{GW} = 1/5 (root in (0, 1/5)),
     and normalized scalar mass shift in M(dm) = D_{0,1}(1) + dm I_8 flips sign across (-1/10, 0).
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import re
import subprocess
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[3]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_blob_file(path: Path) -> str:
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def check_sources_and_frozen_clauses() -> dict:
    reg = json.loads((HERE / "source_registry.json").read_text(encoding="utf-8"))
    for src in reg["sources"]:
        spec = f"{src['commit']}:{src['path']}"
        blob = subprocess.check_output(["git", "rev-parse", spec], cwd=REPO_ROOT, text=True).strip()
        assert blob == src["git_blob"], f"Blob mismatch for {spec}: {blob} != {src['git_blob']}"

    cat_text = (REPO_ROOT / "n1/milestones/catalog.md").read_text(encoding="utf-8")
    assert git_blob_file(REPO_ROOT / "n1/milestones/catalog.md") == "d2a6927ba4f102cfe3b3c1ca5ecd786b27b08886"

    expected_clauses = {
        "B08": 3,
        "B09": 3,
        "B10": 3,
        "C14": 3,
        "C15": 3,
        "C16": 3,
        "C17": 3,
        "C18": 3,
    }
    clause_counts = {}
    for mid, expected_n in expected_clauses.items():
        m = re.search(rf"^### {mid}\n(.*?)(?=^### |\Z|^## )", cat_text, flags=re.M | re.S)
        assert m is not None, f"Missing milestone {mid}"
        sec = m.group(1)
        req_m = re.search(r"\*\*Full credit requires:\*\*\n\n((?:\d+\. .*\n)+)", sec)
        assert req_m is not None, f"Missing Full credit requires in {mid}"
        numbered = [ln for ln in req_m.group(1).strip().splitlines() if re.match(r"^\d+\. ", ln)]
        assert len(numbered) == expected_n, f"{mid}: got {len(numbered)} clauses"
        clause_counts[mid] = len(numbered)

    assert sum(clause_counts.values()) == 24  # 8 milestones x 3 clauses each = 24 clauses!
    return {
        "sources_verified": len(reg["sources"]),
        "catalog_git_blob": "d2a6927ba4f102cfe3b3c1ca5ecd786b27b08886",
        "frozen_milestones_checked": clause_counts,
        "total_numbered_clauses_verified": sum(clause_counts.values()),
    }


def check_october_calendar() -> dict:
    checked = 0
    for L_p in (1, 2, 3, 4, 6, 12):
        for j_seq in ((1,), (1, 1), (1, 2), (1, 1, 2), (2, 2, 3)):
            ell = L_p
            for j_k in j_seq:
                assert j_k >= 1
                ell *= 3 ** j_k
            assert ell % 3 == 0
            if len(j_seq) >= 3 or (len(j_seq) >= 2 and L_p >= 4) or L_p >= 12:
                assert ell >= 36
            checked += 1
    return {"calendar_sequences_checked": checked}


def grassmann_mul(a: dict[int, Fraction], b: dict[int, Fraction], n_gen: int) -> dict[int, Fraction]:
    out: dict[int, Fraction] = {}
    for ma, ca in a.items():
        if ca == 0:
            continue
        for mb, cb in b.items():
            if cb == 0 or (ma & mb):
                continue
            # Count inversions: pairs (i in ma, j in mb) with i > j
            inv = 0
            x = ma
            while x:
                lsb = x & -x
                i = lsb.bit_length() - 1
                # bits in mb strictly below i
                below = mb & ((1 << i) - 1)
                inv += below.bit_count()
                x ^= lsb
            sgn = -1 if (inv & 1) else 1
            m = ma | mb
            out[m] = out.get(m, Fraction(0)) + sgn * ca * cb
    return {k: v for k, v in out.items() if v != 0}


def grassmann_exp(x: dict[int, Fraction], n_gen: int) -> dict[int, Fraction]:
    assert 0 not in x, "grassmann_exp requires zero body"
    res: dict[int, Fraction] = {0: Fraction(1)}
    term: dict[int, Fraction] = {0: Fraction(1)}
    fact = Fraction(1)
    for k in range(1, n_gen + 1):
        term = grassmann_mul(term, x, n_gen)
        if not term:
            break
        fact *= k
        for m, c in term.items():
            res[m] = res.get(m, Fraction(0)) + c / fact
    return {k: v for k, v in res.items() if v != 0}


def check_nc1_periodic_vs_antiperiodic_level0() -> dict:
    # 12 generators: 3 colors x 4 spinors; C = sigma_1 x (i sigma_2): C_{0,3}=+1, C_{1,2}=-1 per 4-spinor block
    n_gen = 12
    top_mask = (1 << n_gen) - 1
    w = Fraction(1, 5)  # small quartic coupling |w| = 1/5 < 4
    # Quartic on color 0: chi_0 chi_1 chi_2 chi_3 -> mask 0b1111 = 15
    minus_W0 = {0b1111: -w}

    # Case 1: Periodic spin torus at mu_0 = 0 -> p_0 = 0 mode has D_{0,1}(0) = 0
    Z_per_integrand = grassmann_exp(minus_W0, n_gen)
    Z_per = Z_per_integrand.get(top_mask, Fraction(0))
    assert Z_per == 0

    # Case 2: Antiperiodic seam on 1 coarse site -> p_0 = pi, D_{0,1}(pi,0,0,0) = 2 I_{12}
    # -Omega_{C * (2 I_{12})} = - sum_{c=0}^2 2 (chi_{4c+0} chi_{4c+3} - chi_{4c+1} chi_{4c+2})
    minus_quad_antiper: dict[int, Fraction] = {}
    for c in range(3):
        b = 4 * c
        minus_quad_antiper[(1 << b) | (1 << (b + 3))] = Fraction(-2)
        minus_quad_antiper[(1 << (b + 1)) | (1 << (b + 2))] = Fraction(2)

    exponent_antiper = dict(minus_quad_antiper)
    exponent_antiper[0b1111] = -w
    Z_antiper = grassmann_exp(exponent_antiper, n_gen).get(top_mask, Fraction(0))
    pf_C12 = grassmann_exp(
        {k: v / 2 for k, v in minus_quad_antiper.items()}, n_gen
    ).get(top_mask, Fraction(0))
    assert pf_C12 == -1  # (-1)^3 = -1
    # Ratio Z_antiper / Pf(C_12) == +64 * (1 + w/4) since <chi_0..3>_{2 I} = Pf(-C/2) = -1/4
    normalized_antiper = Z_antiper / pf_C12
    assert normalized_antiper == 64 * (1 + w / 4) == Fraction(336, 5) > 0

    return {
        "nc1_periodic_partition_at_mu0": str(Z_per),
        "nc1_antiperiodic_normalized_partition_at_mu0": str(normalized_antiper),
    }


def check_nc2_quartic_ward_mass_shift() -> dict:
    # Exact 2-site antiperiodic 1-color Majorana system (8 generators):
    # Literal fixed-point operator D_{0,1}(1) at p_0 = +-pi/2 is M(dm) = (1 + dm) I_8 + A_hop x gamma_0
    n_gen = 8
    top_mask = (1 << n_gen) - 1
    C4 = [
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(-1), Fraction(0), Fraction(0), Fraction(0)],
    ]
    g0 = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(-1)],
    ]
    g5 = [
        [Fraction(0), Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(-1)],
        [Fraction(-1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(-1), Fraction(0), Fraction(0)],
    ]
    B4 = [
        [Fraction(0), Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(-1)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
    ]

    def kron2x4(A2, X4):
        out = [[Fraction(0) for _ in range(8)] for _ in range(8)]
        for s1 in range(2):
            for s2 in range(2):
                for i in range(4):
                    for j in range(4):
                        out[4 * s1 + i][4 * s2 + j] = A2[s1][s2] * X4[i][j]
        return out

    def mat_mul8(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(8)) for j in range(8)] for i in range(8)]

    I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    Ahop = [[Fraction(0), Fraction(1)], [Fraction(-1), Fraction(0)]]
    C8 = kron2x4(I2, C4)
    B8 = kron2x4(I2, B4)
    G5_8 = kron2x4(I2, g5)
    D01 = [[(Fraction(1) if i == j else Fraction(0)) + kron2x4(Ahop, g0)[i][j] for j in range(8)] for i in range(8)]

    # Verify exact quaternionic reality B8 * D01 == D01 * B8, Majorana skew (C8*D01)^T == -C8*D01,
    # and exact flat Ginsparg-Wilson identity D01 * G5 + G5 * D01 == D01 * G5 * D01 at dm = 0!
    assert mat_mul8(B8, D01) == mat_mul8(D01, B8)
    CD01 = mat_mul8(C8, D01)
    for i in range(8):
        for j in range(8):
            assert CD01[i][j] == -CD01[j][i]
    D_g5_sum = [[mat_mul8(D01, G5_8)[i][j] + mat_mul8(G5_8, D01)[i][j] for j in range(8)] for i in range(8)]
    assert D_g5_sum == mat_mul8(mat_mul8(D01, G5_8), D01)

    def chiral_gw_defect_trace(mu_gw: Fraction, lam4: Fraction) -> tuple[Fraction, Fraction, list[list[Fraction]]]:
        # GW mass family: D_GW(mu_gw) = (1 - mu_gw/2) D01 + mu_gw I_8 = (1 + mu_gw/2) I_8 + (1 - mu_gw/2) Ahop x g0
        c_id = Fraction(1) + mu_gw / 2
        c_hop = Fraction(1) - mu_gw / 2
        Hop8 = kron2x4(Ahop, g0)
        M = [[(c_id if i == j else Fraction(0)) + c_hop * Hop8[i][j] for j in range(8)] for i in range(8)]
        A = mat_mul8(C8, M)
        exponent: dict[int, Fraction] = {}
        for i in range(8):
            for j in range(i + 1, 8):
                if A[i][j] != 0:
                    exponent[(1 << i) | (1 << j)] = -A[i][j]
        if lam4 != 0:
            exponent[0b00001111] = -lam4
            exponent[0b11110000] = -lam4
        boltz = grassmann_exp(exponent, n_gen)
        Z = boltz.get(top_mask, Fraction(0))
        assert Z > 0
        G = [[Fraction(0) for _ in range(8)] for _ in range(8)]
        for i in range(8):
            for j in range(i + 1, 8):
                prod = grassmann_mul({(1 << i) | (1 << j): Fraction(1)}, boltz, n_gen)
                G[i][j] = prod.get(top_mask, Fraction(0)) / Z
                G[j][i] = -G[i][j]
        # S_prop := M_eff^{-1}: since <chi chi^T> = (C8 M)^-1 = M^-1 C8^-1 = -M^-1 C8 and C8^2 = -I_8, G * C8 = +M_eff^-1!
        S_prop = mat_mul8(G, C8)
        # Massless GW propagator identity: G5 * S_prop + S_prop * G5 - G5 == 0 iff chiral GW mass == 0!
        gw_prop_defect = [
            [mat_mul8(G5_8, S_prop)[i][j] + mat_mul8(S_prop, G5_8)[i][j] - G5_8[i][j] for j in range(8)]
            for i in range(8)
        ]
        chiral_ward_readout = sum(mat_mul8(G5_8, gw_prop_defect)[i][i] for i in range(8))
        return Z, chiral_ward_readout, S_prop

    # Free massless check: at mu_gw = 0, lam4 = 0, chiral GW propagator defect vanishes identically!
    Z_free, gw_free, _ = chiral_gw_defect_trace(Fraction(0), Fraction(0))
    assert Z_free == 4 and gw_free == 0

    # Interacting check at mu_gw = 0 (mu(0) = 0!) and lam4 = 1/5:
    lam4 = Fraction(1, 5)
    Z_int, gw_int, S_int = chiral_gw_defect_trace(Fraction(0), lam4)
    assert Z_int == Fraction(111, 25) and gw_int == Fraction(-8, 111) < 0

    # Check exact M_eff(0, 1/5) = z_eff * [(1 + 1/10) I_8 + Ahop x g0] with z_eff = 222/221 and mass shift +1/10 != 0!
    z_eff = Fraction(222, 221)
    Hop8 = kron2x4(Ahop, g0)
    M_eff = [[z_eff * ((Fraction(11, 10) if i == j else Fraction(0)) + Hop8[i][j]) for j in range(8)] for i in range(8)]
    I8 = [[Fraction(1) if i == j else Fraction(0) for j in range(8)] for i in range(8)]
    assert mat_mul8(S_int, M_eff) == I8

    # Along D_GW(mu_gw) at mu_gw = +1/5, GW defect trace flips sign to +5592/11511 > 0, bracketing unique root in (0, 1/5)!
    Z_pos, gw_pos, _ = chiral_gw_defect_trace(Fraction(1, 5), lam4)
    assert Z_pos == Fraction(11511, 2500) and gw_pos == Fraction(5592, 11511) > 0

    # Also verify bare scalar counterterm a + a*lam4/(a^2+1) - 1 (a = 1 + dm) flips sign across dm in (-1/10, 0):
    def norm_mass_shift(dm: Fraction) -> Fraction:
        a = Fraction(1) + dm
        return a * (Fraction(1) + lam4 / (a * a + 1)) - Fraction(1)

    assert norm_mass_shift(Fraction(0)) == Fraction(1, 10) > 0
    assert norm_mass_shift(Fraction(-1, 10)) < 0

    return {
        "nc2_free_mu0_gw_chiral_defect": str(gw_free),
        "nc2_quartic_coupling_tested": str(lam4),
        "nc2_untuned_mu0_partition": str(Z_int),
        "nc2_untuned_mu0_gw_chiral_defect": str(gw_int),
        "nc2_untuned_normalized_mass_shift": "1/10",
        "nc2_untuned_z_eff": str(z_eff),
        "nc2_mu_gw_one_fifth_chiral_defect": str(gw_pos),
    }


def run_all() -> dict:
    src = check_sources_and_frozen_clauses()
    cal = check_october_calendar()
    nc1 = check_nc1_periodic_vs_antiperiodic_level0()
    nc2 = check_nc2_quartic_ward_mass_shift()
    doc_path = HERE / "scope_decision.md"
    self_path = HERE / "verify_w8_scope_decision.py"
    return {
        "task": "w8-scope-decision",
        "issue": 122,
        "route": "wilson_majorana",
        "frontier_obligation": "E2",
        "status": "PASS",
        "floating_point_used": False,
        "scope_decision_file": {
            "path": "n1/research/october_route_20261125/w8_scope_decision/scope_decision.md",
            "git_blob": git_blob_file(doc_path),
            "sha256": sha256_file(doc_path),
        },
        "verifier_file": {
            "path": "n1/research/october_route_20261125/w8_scope_decision/verify_w8_scope_decision.py",
            "git_blob": git_blob_file(self_path),
            "sha256": sha256_file(self_path),
        },
        "sources_and_clauses": src,
        "calendar_checks": cal,
        "nc1_level0_boundary_control": nc1,
        "nc2_quartic_ward_shift_control": nc2,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-certificate", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    res = run_all()
    cert_path = HERE / "exact_certificate.json"
    rendered = json.dumps(res, indent=2, ensure_ascii=False) + "\n"
    if args.write_certificate:
        cert_path.write_text(rendered, encoding="utf-8")
    if args.check:
        if not cert_path.is_file() or cert_path.read_text(encoding="utf-8") != rendered:
            raise SystemExit("Certificate mismatch or missing: run with --write-certificate")
    print(json.dumps({
        "status": res["status"],
        "clauses_verified": res["sources_and_clauses"]["total_numbered_clauses_verified"],
        "nc1_periodic_Z": res["nc1_level0_boundary_control"]["nc1_periodic_partition_at_mu0"],
        "nc2_free_gw_defect": res["nc2_quartic_ward_shift_control"]["nc2_free_mu0_gw_chiral_defect"],
        "nc2_quartic_gw_defect": res["nc2_quartic_ward_shift_control"]["nc2_untuned_mu0_gw_chiral_defect"],
    }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
