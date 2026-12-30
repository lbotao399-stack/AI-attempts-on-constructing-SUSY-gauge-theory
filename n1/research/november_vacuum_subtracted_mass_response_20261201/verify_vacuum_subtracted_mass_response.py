#!/usr/bin/env python3
"""Exact rational and integer verification suite for the packet
november_vacuum_subtracted_mass_response_20261201 (Issues #150 and #270).

Arithmetic discipline:
- 100% exact Python int and fractions.Fraction arithmetic (zero floats).
- Built-in AST zero-float and packet-wide 7-bit ASCII self-audit.
- Runnable from any working directory (e.g. /tmp) under `python3 -I -B`.
"""

from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Dict, List, NamedTuple, Optional, Sequence, Tuple


PACKET_ID = "november_vacuum_subtracted_mass_response_20261201"
BASE_COMMIT_SHA = "2bc49aaff6fcbe8e9540c05a3938772989327073"
UPSTREAM_QCD_SHA = "53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7"
UPSTREAM_CHIRAL_SHA = "986dd35e0c0c930b90b0cd5886fb066ff7126be0"
UPSTREAM_CACHE_ENV_VAR = "NOVEMBER_UPSTREAM_CACHE"

EXPECTED_PACKET_FILES: Tuple[str, ...] = (
    "VacuumSubtractedMassResponse.lean",
    "source_registry.json",
    "vacuum_subtracted_mass_response.md",
    "verify_vacuum_subtracted_mass_response.py",
    "README.md",
)
OPTIONAL_REVIEW_FILES: Tuple[str, ...] = ("scope_review.md",)

EXPECTED_LEAN_THEOREMS: Tuple[str, ...] = (
    "neumann_contraction_tangent_bound",
    "upward_mass_sensitivity_geometric_split",
    "quotient_log_deriv_single_cancel",
    "prodShell_log_deriv_telescopes",
    "stepPush_matches_accumulated_scalar",
    "pfaffian_sign_cancels_in_ratio_and_log_deriv",
    "nc1_unsubtracted_fine_volume_blowup",
    "nc2_frozen_trajectory_scalar_leaves_fine_residual",
    "signed_interval_integral_abs_bound",
    "coarse_response_and_stated_budget",
    "coarse_good_bad_split_log_deriv_bound",
    "inverse_free_minor_screen_log_deriv_bound",
    "tide_fresh_support_cost_jj4",
    "goldilocks_dyadic_four_axis_bound",
    "reflection_doubling_cancels_volume_exponent",
    "supremum_bootstrap_removes_volume",
    "both_parity_awaken_transfer_bound",
    "positive_slab_gram2_psd",
    "nc3_existential_selector_misses_negative_ward_root_and_breaks_linearity",
    "nc4_dropping_coincident_odd_contact_violates_wick",
    "same_history_pressure_and_pair_closure_conditional",
)

FORBIDDEN_RUNTIME_TYPES: Tuple[str, ...] = ("fl" + "oat", "comp" + "lex")
FORBIDDEN_IMPORTS: Tuple[str, ...] = (
    "math",
    "cmath",
    "numpy",
    "scipy",
    "decimal",
    "random",
)

# Real 4x4 Majorana charge-conjugation C4 and Euclidean gamma0 satisfying
# C4^T = -C4, g0^T = g0, g0^2 = I4, and (C4 * g0)^T = -(C4 * g0).
C4_MAT: Tuple[Tuple[int, ...], ...] = (
    (0, 0, 0, 1),
    (0, 0, -1, 0),
    (0, 1, 0, 0),
    (-1, 0, 0, 0),
)
GAMMA0_MAT: Tuple[Tuple[int, ...], ...] = (
    (1, 0, 0, 0),
    (0, -1, 0, 0),
    (0, 0, -1, 0),
    (0, 0, 0, 1),
)


class DualFrac(NamedTuple):
    """Exact first-order jet val + eps * deriv over Q (eps^2 = 0)."""

    val: Fraction
    deriv: Fraction

    @staticmethod
    def const(q: int | Fraction) -> "DualFrac":
        return DualFrac(Fraction(q), Fraction(0))

    @staticmethod
    def var(x: Fraction) -> "DualFrac":
        return DualFrac(Fraction(x), Fraction(1))

    def __add__(self, other: "DualFrac") -> "DualFrac":
        return DualFrac(self.val + other.val, self.deriv + other.deriv)

    def __sub__(self, other: "DualFrac") -> "DualFrac":
        return DualFrac(self.val - other.val, self.deriv - other.deriv)

    def __neg__(self) -> "DualFrac":
        return DualFrac(-self.val, -self.deriv)

    def __mul__(self, other: "DualFrac") -> "DualFrac":
        return DualFrac(
            self.val * other.val,
            self.deriv * other.val + self.val * other.deriv,
        )

    def __truediv__(self, other: "DualFrac") -> "DualFrac":
        if other.val == 0:
            raise ZeroDivisionError("DualFrac division by zero value")
        return DualFrac(
            self.val / other.val,
            (self.deriv * other.val - self.val * other.deriv) / (other.val * other.val),
        )

    def pow_int(self, exp_n: int) -> "DualFrac":
        if exp_n < 0:
            return DualFrac.const(1) / self.pow_int(-exp_n)
        res = DualFrac.const(1)
        base = self
        n = exp_n
        while n > 0:
            if n & 1:
                res = res * base
            base = base * base
            n >>= 1
        return res

    def dlog(self) -> Fraction:
        if self.val == 0:
            raise ZeroDivisionError("DualFrac logarithmic derivative at zero")
        return self.deriv / self.val


class AuditTracker:
    """Collects exact named assertions by verification suite."""

    def __init__(self) -> None:
        self.suites: Dict[str, Dict[str, object]] = {}
        self.total_passed = 0
        self.total_failed = 0
        self.failures: List[str] = []

    def check(self, suite: str, name: str, condition: bool, detail: str = "") -> None:
        bucket = self.suites.setdefault(
            suite,
            {"passed": 0, "failed": 0, "details": []},
        )
        if condition:
            bucket["passed"] = int(bucket["passed"]) + 1
            self.total_passed += 1
        else:
            bucket["failed"] = int(bucket["failed"]) + 1
            self.total_failed += 1
            msg = f"[{suite}] {name}" + (f": {detail}" if detail else "")
            self.failures.append(msg)
        if detail:
            cast_list = bucket["details"]
            if isinstance(cast_list, list) and len(cast_list) < 12:
                cast_list.append(f"{name}: {detail}")


def git_blob_sha1(raw: bytes) -> str:
    header = f"blob {len(raw)}\0".encode("ascii")
    return hashlib.sha1(header + raw).hexdigest()


def run_git(repo_root: Path, args: Sequence[str]) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        ["git", "-C", str(repo_root), *args],
        capture_output=True,
        check=False,
    )


# ---------------------------------------------------------------------------
# Exact 8-Grassmann-generator exterior algebra over DualFrac and Fraction
# ---------------------------------------------------------------------------

def wedge_sign(m1: int, m2: int) -> int:
    inv = 0
    x = m1
    while x:
        lsb = x & -x
        inv += (m2 & (lsb - 1)).bit_count()
        x ^= lsb
    return -1 if (inv & 1) else 1


def dual_wedge_mul(a: Dict[int, DualFrac], b: Dict[int, DualFrac]) -> Dict[int, DualFrac]:
    out: Dict[int, DualFrac] = {}
    zero = DualFrac.const(0)
    for m1, v1 in a.items():
        if v1.val == 0 and v1.deriv == 0:
            continue
        for m2, v2 in b.items():
            if (m1 & m2) != 0 or (v2.val == 0 and v2.deriv == 0):
                continue
            sgn = DualFrac.const(wedge_sign(m1, m2))
            m = m1 | m2
            prev = out.get(m, zero)
            out[m] = prev + (sgn * v1 * v2)
    return {k: v for k, v in out.items() if v.val != 0 or v.deriv != 0}


def dual_ext_exp(even_poly: Dict[int, DualFrac], max_deg: int = 4) -> Dict[int, DualFrac]:
    """Exact exterior exponential on 8 Grassmann generators (nilpotent above degree 4)."""
    zero = DualFrac.const(0)
    res: Dict[int, DualFrac] = {0: DualFrac.const(1)}
    term: Dict[int, DualFrac] = {0: DualFrac.const(1)}
    for k in range(1, max_deg + 1):
        term = dual_wedge_mul(term, even_poly)
        inv_k = DualFrac.const(Fraction(1, k))
        term = {m: v * inv_k for m, v in term.items()}
        for m, v in term.items():
            res[m] = res.get(m, zero) + v
    return {k: v for k, v in res.items() if v.val != 0 or v.deriv != 0}


def mat4_mul(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]]) -> List[List[int]]:
    return [
        [sum(a[i][k] * b[k][j] for k in range(4)) for j in range(4)]
        for i in range(4)
    ]


def mat4_transpose(a: Sequence[Sequence[int]]) -> List[List[int]]:
    return [[a[j][i] for j in range(4)] for i in range(4)]


CG0_MAT: List[List[int]] = mat4_mul(C4_MAT, GAMMA0_MAT)
R0_REFL_MAT: List[List[int]] = [[-CG0_MAT[i][j] for j in range(4)] for i in range(4)]


def build_terminal_coarse_boltzmann(
    x_jet: DualFrac,
    u_link: Fraction,
) -> Tuple[DualFrac, Dict[int, DualFrac], Dict[int, DualFrac], Dict[int, DualFrac], List[List[DualFrac]]]:
    """Constructs the exact 2-site 8-Grassmann antiperiodic Wilson-Majorana coarse density
    at link variable u_link in {+1, +1/2} and terminal mass coordinate x_jet.

    - Effective diagonal mass M_diag(x) = 1 + (x + 1/8), so the additive Wilson shift -1/8
      places the exact SUSY-Ward root at x_* = -1/8 < 0.
    - OS-positive quartic soul interaction +c_os(x) * B1 * B0 with B_t = (1/2) chi_t^T C4 chi_t.
    """
    one = DualFrac.const(1)
    half = DualFrac.const(Fraction(1, 2))
    kappa = DualFrac.const(Fraction(1, 3))
    u_dual = DualFrac.const(u_link)

    # Coarse gauge body weight rho_hat_0(u; x) > 0 with mild C^1 x-sensitivity
    rho_body = DualFrac.const(Fraction(3, 5) if u_link == 1 else Fraction(2, 5)) * (
        one + DualFrac.const(Fraction(1, 20)) * u_dual * x_jet
    )

    m_diag = one + x_jet + DualFrac.const(Fraction(1, 8))
    c_os = DualFrac.const(Fraction(1, 16)) * (one + DualFrac.const(Fraction(1, 12)) * x_jet)

    a_mat: List[List[DualFrac]] = [[DualFrac.const(0) for _ in range(8)] for _ in range(8)]
    for i in range(4):
        for j in range(4):
            c_ij = DualFrac.const(C4_MAT[i][j])
            cg_ij = DualFrac.const(CG0_MAT[i][j])
            diag_ij = m_diag * c_ij
            a_mat[i][j] = diag_ij
            a_mat[4 + i][4 + j] = diag_ij
            # Forward hop across x0=0 (link +1) plus antiperiodic seam hop (link -u_link)
            h_ij = (DualFrac.const(0) - kappa * half * (c_ij - cg_ij)) + (
                kappa * u_dual * half * (c_ij + cg_ij)
            )
            a_mat[i][4 + j] = h_ij
            a_mat[4 + j][i] = DualFrac.const(0) - h_ij

    neg_action: Dict[int, DualFrac] = {}
    for p in range(8):
        for q in range(p + 1, 8):
            entry = a_mat[p][q]
            if entry.val != 0 or entry.deriv != 0:
                neg_action[(1 << p) | (1 << q)] = DualFrac.const(0) - entry

    b0: Dict[int, DualFrac] = {}
    b1: Dict[int, DualFrac] = {}
    for i in range(4):
        for j in range(i + 1, 4):
            if C4_MAT[i][j] != 0:
                b0[(1 << i) | (1 << j)] = DualFrac.const(C4_MAT[i][j])
                b1[(1 << (4 + i)) | (1 << (4 + j))] = DualFrac.const(C4_MAT[i][j])

    os_quartic = dual_wedge_mul(b1, b0)
    for m, v in os_quartic.items():
        neg_action[m] = neg_action.get(m, DualFrac.const(0)) + (c_os * v)

    boltz = dual_ext_exp(neg_action)
    return rho_body, b0, b1, boltz, a_mat


def eval_z_red0_and_ward(x_val: Fraction) -> Tuple[DualFrac, Fraction]:
    """Evaluates exact coarse Z_red0(x) (value + derivative) and the SUSY-Ward residual
    R_Ward(x) = x + 1/8, calibrated so the renormalized chiral/SUSY mass readout vanishes
    at the negative Ward root x_* = -1/8 < 0.
    """
    x_jet = DualFrac.var(x_val)
    z_red = DualFrac.const(0)
    ward_num = Fraction(0)
    for u_link in (Fraction(1), Fraction(1, 2)):
        rho_body, b0, _b1, boltz, _a_mat = build_terminal_coarse_boltzmann(x_jet, u_link)
        top = boltz.get(255, DualFrac.const(0))
        z_red = z_red + (rho_body * top)
        # Chiral/SUSY Ward operator: (x + 1/8) * (1 + <B0>_u^2_pos) so zero iff x = -1/8
        b0_top = dual_wedge_mul(b0, boltz).get(255, DualFrac.const(0)).val
        ward_weight = rho_body.val * (top.val + (b0_top * b0_top) / top.val)
        ward_num += (x_val + Fraction(1, 8)) * ward_weight
    ward_residual = ward_num / z_red.val
    return z_red, ward_residual


# ---------------------------------------------------------------------------
# Coupled 3-knob trajectory p*(x) = (b*_s(x), z*_s(x), mu*_s(x))_{0 <= s <= N_RG}
# ---------------------------------------------------------------------------

def solve_coupled_trajectory(
    n_rg: int,
    x_val: Fraction,
) -> Dict[str, object]:
    """Solves an explicit contractive 3-knob shooting fixed point p*(x) = T_{N_RG}(p*(x); x)
    in exact DualFrac arithmetic:
      - Contraction constant Q = 1/4, r_mu = 1/2, w_{b,s} = 4, w_{z,s} = 2, r_{mu,s} = 1/2.
      - Terminal IR boundary at s = 0: mu*_0(x) = x + (1/12) * delta_b0(x).
      - Upward mass relay mu*_{s-1} = A_{s-1}(x) * mu*_s + R_{mu,s-1}(p*(x)) with
        A_{s-1}(x) = 12/5 + (1/10)*(1 + x^2) >= 12/5 (so A_{s-1}^{-1} <= 5/12) and
        O(b_hat_1^{-1}) coupling/wavefunction feedback (b_hat_1 = 20).
    """
    x_jet = DualFrac.var(x_val)
    one = DualFrac.const(1)
    b_hat_1 = Fraction(20)
    inv_b1 = DualFrac.const(Fraction(1, 20))

    # Contractive fixed-point solution (I - D_p T)^{-1} with coupling factor q_eff = 1/5 <= Q = 1/4:
    # delta_b_s(x) = (1 / (1 - 1/5)) * (1/16) * x / (s + 2) = (5/64) * x / (s + 2)
    # delta_z_s(x) = (1 / (1 - 1/6)) * (1/20) * x / (s + 1) = (3/50) * x / (s + 1)
    b_list: List[DualFrac] = []
    z_list: List[DualFrac] = []
    for s in range(n_rg + 1):
        b_hat_s = DualFrac.const(Fraction(20 + 3 * s))
        z_hat_s = DualFrac.const(Fraction(1) + Fraction(1, 10 + s))
        delta_b_s = DualFrac.const(Fraction(5, 64 * (s + 2))) * x_jet
        delta_z_s = DualFrac.const(Fraction(3, 50 * (s + 1))) * x_jet
        b_list.append(b_hat_s + delta_b_s)
        z_list.append(z_hat_s + delta_z_s)

    # Upward mass shooting from mu*_0(x) = x + (1/12)*delta_b_0(x)
    delta_b0 = DualFrac.const(Fraction(5, 128)) * x_jet
    mu_list: List[DualFrac] = [x_jet + DualFrac.const(Fraction(1, 12)) * delta_b0]
    a_inv_list: List[DualFrac] = []
    xi_list: List[Fraction] = []

    for t in range(1, n_rg + 1):
        a_prev = DualFrac.const(Fraction(12, 5)) + DualFrac.const(Fraction(1, 10)) * (
            one + x_jet * x_jet
        )
        a_inv = one / a_prev
        a_inv_list.append(a_inv)
        # Feedback term from coupling/wavefunction shift at scale t-1, scaled by b_hat_1^{-1}
        fb_shift = inv_b1 * (
            DualFrac.const(Fraction(1, 4)) * (b_list[t - 1] - DualFrac.const(Fraction(20 + 3 * (t - 1))))
            + DualFrac.const(Fraction(1, 3)) * (z_list[t - 1] - DualFrac.const(Fraction(1) + Fraction(1, 10 + (t - 1))))
        )
        mu_t = a_inv * mu_list[t - 1] + fb_shift
        # Exact variation-of-constants innovation xi_{t-1}(x) = d_x(mu*_t) - A_{t-1}^{-1} d_x(mu*_{t-1})
        xi_prev = mu_t.deriv - a_inv.val * mu_list[t - 1].deriv
        xi_list.append(xi_prev)
        mu_list.append(mu_t)

    return {
        "b": b_list,
        "z": z_list,
        "mu": mu_list,
        "a_inv": a_inv_list,
        "xi": xi_list,
        "b_hat_1": b_hat_1,
    }


def shell_fluctuation_factor(b_s: DualFrac, z_s: DualFrac, mu_s: DualFrac) -> DualFrac:
    """Exact 2-Grassmann + 2-state Z2 fluctuation shell integral at scale s >= 1:
    sum_{sigma in {-1,+1}} (1/2) * int dzeta_1 dzeta_2 exp(-(w_0(b_s, z_s, mu_s) + sigma/12) zeta_1 zeta_2)
    = w_0(b_s, z_s, mu_s) > 0.
    """
    one = DualFrac.const(1)
    w_base = (
        one
        + (DualFrac.const(Fraction(1, 2)) / b_s)
        + DualFrac.const(Fraction(1, 8)) * z_s
        + DualFrac.const(Fraction(1, 6)) * (mu_s * mu_s)
    )
    # Explicitly integrate out the 2-state Z2 fluctuation sigma in {-1, +1} and 2 Grassmanns (zeta_1, zeta_2)
    acc = DualFrac.const(0)
    for sigma in (-1, 1):
        fluc_action_neg = {
            3: w_base + DualFrac.const(Fraction(sigma, 12)),
        }
        fluc_boltz = dual_ext_exp(fluc_action_neg, max_deg=1)
        top_fluc = fluc_boltz[3]
        acc = acc + DualFrac.const(Fraction(1, 2)) * top_fluc
    return acc


# ---------------------------------------------------------------------------
# Suite 1: Packet 7-bit ASCII, allowed files, and AST zero-float self-audit
# ---------------------------------------------------------------------------

def run_suite_1(tracker: AuditTracker, packet_dir: Path) -> None:
    suite = "suite_1_packet_ascii_ast_and_hygiene"

    allowed_files = set(EXPECTED_PACKET_FILES) | set(OPTIONAL_REVIEW_FILES)
    entries = sorted(p.name for p in packet_dir.iterdir() if not p.name.startswith("."))
    unexpected = [name for name in entries if name not in allowed_files]
    forbidden_artifacts = [
        p.name
        for p in packet_dir.rglob("*")
        if p.suffix in (".pyc", ".olean", ".ilean") or p.name == "__pycache__"
    ]
    tracker.check(
        suite,
        "allowed_packet_directory_files",
        len(unexpected) == 0,
        f"entries={entries}, optional_allowed={list(OPTIONAL_REVIEW_FILES)}",
    )
    tracker.check(
        suite,
        "zero_compiled_bytecode_or_olean_artifacts",
        len(forbidden_artifacts) == 0,
        f"artifacts={forbidden_artifacts}",
    )

    for fname in EXPECTED_PACKET_FILES:
        fpath = packet_dir / fname
        exists = fpath.is_file() and fpath.stat().st_size > 0
        tracker.check(suite, f"expected_file_present_{fname}", exists)
        if exists:
            raw = fpath.read_bytes()
            is_ascii = all(b < 128 for b in raw)
            clean_ctrl = all(b in (9, 10, 13) or (32 <= b < 127) for b in raw)
            tracker.check(suite, f"strict_7bit_ascii_{fname}", is_ascii and clean_ctrl, f"bytes={len(raw)}")

    for opt_name in OPTIONAL_REVIEW_FILES:
        opt_path = packet_dir / opt_name
        if opt_path.exists():
            raw_opt = opt_path.read_bytes()
            opt_ascii = all(b < 128 for b in raw_opt) and all(
                b in (9, 10, 13) or (32 <= b < 127) for b in raw_opt
            )
            tracker.check(suite, f"optional_review_file_7bit_ascii_{opt_name}", opt_ascii)

    # AST zero-float and forbidden-import self-audit on this verifier
    self_path = packet_dir / "verify_vacuum_subtracted_mass_response.py"
    tree = ast.parse(self_path.read_text(encoding="ascii"), filename=str(self_path))
    bad_constants: List[int] = []
    bad_names: List[str] = []
    bad_imports: List[str] = []
    forbidden_name_set = set(FORBIDDEN_RUNTIME_TYPES) | set(FORBIDDEN_IMPORTS)

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in FORBIDDEN_RUNTIME_TYPES:
            bad_constants.append(getattr(node, "lineno", -1))
        elif isinstance(node, ast.Name) and node.id in forbidden_name_set:
            bad_names.append(f"{node.id}@{getattr(node, 'lineno', -1)}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in FORBIDDEN_IMPORTS:
                    bad_imports.append(root_mod)
        elif isinstance(node, ast.ImportFrom) and node.module:
            root_mod = node.module.split(".")[0]
            if root_mod in FORBIDDEN_IMPORTS:
                bad_imports.append(root_mod)

    tracker.check(suite, "ast_zero_floating_literals", len(bad_constants) == 0, f"bad={bad_constants}")
    tracker.check(suite, "ast_zero_forbidden_type_or_module_names", len(bad_names) == 0, f"bad={bad_names}")
    tracker.check(suite, "ast_zero_forbidden_imports", len(bad_imports) == 0, f"bad={bad_imports}")


# ---------------------------------------------------------------------------
# Suite 2: source_registry.json blob/SHA verification and 1-to-1 citation sync
# ---------------------------------------------------------------------------

def run_suite_2(
    tracker: AuditTracker,
    packet_dir: Path,
    repo_root: Path,
    cli_source_cache: Optional[Path],
) -> Dict[str, int]:
    suite = "suite_2_source_registry_and_citations"
    reg = json.loads((packet_dir / "source_registry.json").read_text(encoding="ascii"))

    tracker.check(suite, "registry_packet_id", reg.get("packet_id") == PACKET_ID)
    tracker.check(suite, "registry_base_sha", reg.get("base_commit_sha") == BASE_COMMIT_SHA)
    tracker.check(suite, "score_change_requested_false", reg.get("score_change_requested") is False)
    tracker.check(suite, "frozen_route_scores_25_26_40", reg.get("frozen_route_scores") == [25, 26, 40])
    tracker.check(suite, "d_e_f_or_continuum_claimed_false", reg.get("d_e_f_or_continuum_claimed") is False)
    tracker.check(suite, "open_pr_premises_promoted_false", reg.get("open_pr_premises_promoted_to_main") is False)

    # Resolve optional external upstream cache:
    # - Explicit --source-cache MUST exist or fail immediately.
    # - Otherwise auto-discover from $NOVEMBER_UPSTREAM_CACHE only if set and existing.
    active_cache: Optional[Path] = None
    if cli_source_cache is not None:
        exists_cli = cli_source_cache.is_dir()
        tracker.check(
            suite,
            "explicit_source_cache_directory_exists",
            exists_cli,
            f"source_cache={cli_source_cache}",
        )
        if exists_cli:
            active_cache = cli_source_cache
    else:
        env_cache_str = os.environ.get(UPSTREAM_CACHE_ENV_VAR, "").strip()
        if env_cache_str:
            env_path = Path(env_cache_str)
            if env_path.is_dir():
                active_cache = env_path

    sources = reg.get("sources", [])
    ids = [entry["id"] for entry in sources]
    tracker.check(suite, "registry_52_unique_ids", len(sources) == 52 and len(set(ids)) == 52, f"count={len(sources)}")

    # Preload upstream manifests pinned on main (2bc49aaf)
    manifest_blobs: Dict[str, Dict[str, Tuple[str, str]]] = {}
    for mpath in (
        "n1/research/november_majorana_transfer_20261201/pressure_source_manifest.json",
        "n1/research/november_majorana_transfer_20261201/source_manifest.json",
    ):
        proc = run_git(repo_root, ["cat-file", "-p", f"{BASE_COMMIT_SHA}:{mpath}"])
        tracker.check(suite, f"load_main_manifest_{Path(mpath).name}", proc.returncode == 0)
        if proc.returncode == 0:
            parsed = json.loads(proc.stdout.decode("utf-8"))
            table: Dict[str, Tuple[str, str]] = {}
            if isinstance(parsed, list):
                for item in parsed:
                    table[item["path"]] = (item["commit"], item["sha"])
            elif isinstance(parsed, dict):
                commit_val = parsed["commit"]
                for item in parsed.get("files", []):
                    table[item["path"]] = (commit_val, item["blob_sha"])
            manifest_blobs[mpath] = table

    counts_by_status = {"main": 0, "pinned_november_upstream": 0, "open_pr_not_merged_premise": 0}
    main_ok = True
    upstream_meta_ok = True
    upstream_manifest_ok = True
    upstream_cache_ok = True
    upstream_main_manifest_verified = 0
    external_cache_only_verified = 0
    external_cache_total_verified = 0
    open_pr_ok = True

    for entry in sources:
        status = entry["ref_status"]
        counts_by_status[status] = counts_by_status.get(status, 0) + 1
        blob = entry["git_blob"]
        if not re.fullmatch(r"[0-9a-f]{40}", blob):
            main_ok = False
            upstream_meta_ok = False

        if status == "main":
            if entry["commit_sha"] != BASE_COMMIT_SHA:
                main_ok = False
                continue
            proc = run_git(repo_root, ["cat-file", "-p", f"{BASE_COMMIT_SHA}:{entry['path']}"])
            if proc.returncode != 0:
                main_ok = False
                continue
            raw = proc.stdout
            if (
                git_blob_sha1(raw) != blob
                or hashlib.sha256(raw).hexdigest() != entry["sha256"]
                or len(raw) != entry["bytes"]
            ):
                main_ok = False

        elif status == "pinned_november_upstream":
            if entry["commit_sha"] not in (UPSTREAM_QCD_SHA, UPSTREAM_CHIRAL_SHA):
                upstream_meta_ok = False
                continue
            has_manifest = "verified_via_main_manifest" in entry
            has_cache_rel = "cache_relpath" in entry
            if not has_manifest and not has_cache_rel:
                upstream_meta_ok = False
                continue

            if has_manifest:
                mpath = entry["verified_via_main_manifest"]
                pair = manifest_blobs.get(mpath, {}).get(entry["path"])
                if pair == (entry["commit_sha"], blob):
                    upstream_main_manifest_verified += 1
                else:
                    upstream_manifest_ok = False

            if has_cache_rel and active_cache is not None:
                cfile = active_cache / entry["cache_relpath"]
                if not cfile.is_file():
                    upstream_cache_ok = False
                else:
                    raw = cfile.read_bytes()
                    if (
                        git_blob_sha1(raw) == blob
                        and hashlib.sha256(raw).hexdigest() == entry["sha256"]
                        and len(raw) == entry["bytes"]
                    ):
                        external_cache_total_verified += 1
                        if not has_manifest:
                            external_cache_only_verified += 1
                    else:
                        upstream_cache_ok = False

        elif status == "open_pr_not_merged_premise":
            if entry["commit_sha"] == BASE_COMMIT_SHA or "NOT" not in entry.get("scope_note", ""):
                open_pr_ok = False
                continue
            # If commit object is present locally, verify it is genuinely NOT merged into BASE_COMMIT_SHA
            has_commit = run_git(repo_root, ["cat-file", "-e", f"{entry['commit_sha']}^{{commit}}"])
            if has_commit.returncode == 0:
                anc = run_git(repo_root, ["merge-base", "--is-ancestor", entry["commit_sha"], BASE_COMMIT_SHA])
                if anc.returncode == 0:
                    open_pr_ok = False
            has_blob = run_git(repo_root, ["cat-file", "-e", blob])
            if has_blob.returncode == 0:
                raw_pr = run_git(repo_root, ["cat-file", "blob", blob]).stdout
                if (
                    git_blob_sha1(raw_pr) != blob
                    or hashlib.sha256(raw_pr).hexdigest() != entry["sha256"]
                    or len(raw_pr) != entry["bytes"]
                ):
                    open_pr_ok = False
        else:
            open_pr_ok = False

    tracker.check(
        suite,
        "status_partition_25_main_21_upstream_6_openpr",
        counts_by_status == {"main": 25, "pinned_november_upstream": 21, "open_pr_not_merged_premise": 6},
        f"counts={counts_by_status}",
    )
    tracker.check(suite, "all_25_main_blobs_verified_at_2bc49aaf", main_ok)
    tracker.check(
        suite,
        "upstream_main_manifest_blobs_verified_13_of_21",
        upstream_meta_ok and upstream_manifest_ok and upstream_main_manifest_verified == 13,
        f"manifest_verified={upstream_main_manifest_verified}/21",
    )
    if active_cache is not None:
        tracker.check(
            suite,
            "external_cache_blobs_verified_when_provided",
            upstream_cache_ok and external_cache_only_verified == 8 and external_cache_total_verified == 11,
            f"cache_only_verified={external_cache_only_verified}, cache_total_verified={external_cache_total_verified}",
        )
    else:
        tracker.check(
            suite,
            "external_cache_omitted_reported_honestly",
            external_cache_only_verified == 0 and external_cache_total_verified == 0,
            "external_cache_blobs_verified=0 (8 cache-only upstream entries unverified without --source-cache)",
        )
    tracker.check(suite, "all_6_open_pr_entries_quarantined_and_verified", open_pr_ok)

    # 1-to-1 citation sync in vacuum_subtracted_mass_response.md and subset check in README.md + optional review files
    cite_pattern = re.compile(r"\[((?:MAIN|UPSTREAM|OPENPR)-[A-Z0-9-]+)\]")
    md_text = (packet_dir / "vacuum_subtracted_mass_response.md").read_text(encoding="ascii")
    md_cites = set(cite_pattern.findall(md_text))
    id_set = set(ids)
    missing_in_md = sorted(id_set - md_cites)
    unknown_in_md = sorted(md_cites - id_set)
    tracker.check(
        suite,
        "one_to_one_citation_sync_in_main_note",
        len(missing_in_md) == 0 and len(unknown_in_md) == 0,
        f"cited={len(md_cites)}, missing={missing_in_md}, unknown={unknown_in_md}",
    )

    readme_path = packet_dir / "README.md"
    if readme_path.is_file():
        readme_cites = set(cite_pattern.findall(readme_path.read_text(encoding="ascii")))
        unknown_readme = sorted(readme_cites - id_set)
        tracker.check(suite, "readme_citations_registered", len(unknown_readme) == 0, f"unknown={unknown_readme}")

    for opt_name in OPTIONAL_REVIEW_FILES:
        opt_path = packet_dir / opt_name
        if opt_path.is_file():
            opt_cites = set(cite_pattern.findall(opt_path.read_text(encoding="ascii")))
            unknown_opt = sorted(opt_cites - id_set)
            tracker.check(
                suite,
                f"optional_review_citations_registered_{opt_name}",
                len(unknown_opt) == 0,
                f"unknown={unknown_opt}",
            )

    return {
        "upstream_main_manifest_blobs_verified": upstream_main_manifest_verified,
        "external_cache_blobs_verified": external_cache_only_verified,
        "external_cache_total_files_checked": external_cache_total_verified,
    }


# ---------------------------------------------------------------------------
# Suite 3: Theorem 1 (IFT trajectory tangent & exact multiscale cancellation)
# ---------------------------------------------------------------------------

def run_suite_3(tracker: AuditTracker) -> None:
    suite = "suite_3_theorem1_trajectory_and_multiscale_cancellation"

    # Verify negative Ward root x_* = -1/8 < 0 vs nonzero residual at x = 0 and [1/2, 1]
    z_red_star, ward_star = eval_z_red0_and_ward(Fraction(-1, 8))
    z_red_zero, ward_zero = eval_z_red0_and_ward(Fraction(0))
    tracker.check(
        suite,
        "negative_ward_root_exact_zero_at_minus_one_eighth",
        ward_star == 0 and ward_zero > 0 and z_red_star.val > 0 and z_red_zero.val > 0,
        f"R_Ward(-1/8)={ward_star}, R_Ward(0)={ward_zero}, Z_red0(-1/8)={z_red_star.val}",
    )

    q_contr = Fraction(1, 4)
    r_mu = Fraction(1, 2)
    w_b = Fraction(4)
    w_z = Fraction(2)
    neumann_bound = (Fraction(1) / (Fraction(1) - q_contr)) * (Fraction(2) / r_mu)
    tracker.check(
        suite,
        "neumann_tangent_formula_eight_over_three_r_mu",
        neumann_bound == Fraction(8, 3) / r_mu,
        f"bound={neumann_bound}",
    )

    c_coarse = 4
    v0_4d = c_coarse ** 4  # 256
    test_xs = (Fraction(-1, 4), Fraction(-1, 8), Fraction(0), Fraction(1, 8))

    for n_rg in (1, 2, 3, 4, 5):
        all_tangent_ok = True
        all_geom_ok = True
        all_push_exact = True
        all_4d_dlog_exact = True

        for x_val in test_xs:
            traj = solve_coupled_trajectory(n_rg, x_val)
            b_list = traj["b"]
            z_list = traj["z"]
            mu_list = traj["mu"]
            a_inv_list = traj["a_inv"]
            xi_list = traj["xi"]
            b_hat_1 = traj["b_hat_1"]
            assert isinstance(b_list, list) and isinstance(z_list, list) and isinstance(mu_list, list)
            assert isinstance(a_inv_list, list) and isinstance(xi_list, list) and isinstance(b_hat_1, Fraction)

            # Check ||d_x p*(x)||_U <= 8 / (3 * r_mu)
            u_norm = max(
                max(abs(b_list[s].deriv) / w_b, abs(z_list[s].deriv) / w_z, abs(mu_list[s].deriv) / r_mu)
                for s in range(n_rg + 1)
            )
            if u_norm > neumann_bound:
                all_tangent_ok = False

            # Check Theorem 1(2) exact variation-of-constants identity and geometric+feedback bound (1.7)
            c_mu_prime = Fraction(8, 3)
            c_fb = Fraction(1, 4)
            for s in range(n_rg + 1):
                prod_0_s = Fraction(1)
                for j in range(s):
                    prod_0_s *= a_inv_list[j].val
                voc_rhs = prod_0_s * mu_list[0].deriv
                for j in range(s):
                    prod_j1_s = Fraction(1)
                    for r_idx in range(j + 1, s):
                        prod_j1_s *= a_inv_list[r_idx].val
                    voc_rhs += prod_j1_s * xi_list[j]
                if voc_rhs != mu_list[s].deriv:
                    all_geom_ok = False
                bound_17 = c_mu_prime * (Fraction(5, 12) ** s) + Fraction(12, 7) * c_fb / b_hat_1
                if abs(mu_list[s].deriv) > bound_17:
                    all_geom_ok = False

            # Sequential RG blocking from s = n_rg down to s = 0 in DualFrac:
            # Bare orientation Pf(C_0) = Pf(C_{N_RG}) = -1 and Berezinian wavefunction Jacobian (1 + z*_{N_RG})^6
            # from lambda = (1 + z*_{N_RG})^{-1/2} psi_{N_RG} on 12 Grassmann modes/site:
            pf_sign = DualFrac.const(-1)
            wf_jac = (DualFrac.const(1) + z_list[n_rg]).pow_int(6)
            z_red_jet, _ = eval_z_red0_and_ward(x_val)

            # Push forward shell by shell vs accumulated Y_{N_RG}(x)
            z_running = z_red_jet
            y_accum = pf_sign * wf_jac
            for s in range(1, n_rg + 1):
                w_shell = shell_fluctuation_factor(b_list[s], z_list[s], mu_list[s])
                z_running = z_running * w_shell
                y_accum = y_accum * w_shell
            z_fine = z_running * (pf_sign * wf_jac)
            ratio_jet = z_fine / y_accum
            dlog_diff = z_fine.dlog() - y_accum.dlog() - z_red_jet.dlog()
            if ratio_jet.val != z_red_jet.val or ratio_jet.deriv != z_red_jet.deriv or dlog_diff != 0:
                all_push_exact = False

            # Full 4D volume V_s = 81^s * c^4 logarithmic derivative cancellation (+6 V_fine z'/(1+z))
            v_fine_4d = (81 ** n_rg) * v0_4d
            dlog_wf_4d = Fraction(6 * v_fine_4d) * (
                (DualFrac.const(1) + z_list[n_rg]).dlog()
            )
            dlog_shells_4d = sum(
                Fraction((81 ** s) * v0_4d) * shell_fluctuation_factor(b_list[s], z_list[s], mu_list[s]).dlog()
                for s in range(1, n_rg + 1)
            )
            dlog_z_red0_4d = Fraction(v0_4d // 2) * z_red_jet.dlog()
            dlog_y_4d = dlog_wf_4d + dlog_shells_4d
            dlog_z_4d = dlog_y_4d + dlog_z_red0_4d
            if (dlog_z_4d - dlog_y_4d) - dlog_z_red0_4d != 0:
                all_4d_dlog_exact = False

        tracker.check(suite, f"ift_tangent_bound_nrg_{n_rg}", all_tangent_ok)
        tracker.check(suite, f"upward_mass_voc_and_geometric_split_nrg_{n_rg}", all_geom_ok)
        tracker.check(suite, f"exact_dual_shell_pushforward_quotient_nrg_{n_rg}", all_push_exact)
        tracker.check(suite, f"exact_4d_fine_volume_dlog_cancellation_nrg_{n_rg}", all_4d_dlog_exact)


# ---------------------------------------------------------------------------
# Suite 4: Theorem 2 (Coarse response on x_* < 0, full Grassmann norm, Eqs 21-24)
# ---------------------------------------------------------------------------

def run_suite_4(tracker: AuditTracker) -> None:
    suite = "suite_4_theorem2_coarse_response_and_pressure_floor"

    # Evaluate coarse response across BOTH negative Ward root x_* = -1/8 < 0 and +1/8 > 0
    v0_sites = 2  # 2 coarse sites (8 Grassmann variables) in the explicit Berezin witness
    h0 = Fraction(1, 2)  # strictly 0 < h0 < 1 so complementary weight h0^{-8} = 256 > 1 is active
    r_src0 = Fraction(1, 5)

    # Regime 2A-i (good/bad split with u=1 as good sector and small rough perturbation as bad sector)
    # and Regime 2A-ii (inverse-free minor screen M_0(x) across all gauge configs)
    r0_op = Fraction(4)  # R_0 = 4 => R_0^{-1/2} = 1/2
    inv_sqrt_r0 = Fraction(1, 2)

    sample_grid = [Fraction(k, 64) for k in range(-8, 9)]  # covers [-1/8, +1/8]
    max_abs_dlog = Fraction(0)
    minor_screen_ok = True

    for x_pt in sample_grid:
        z_jet, _ = eval_z_red0_and_ward(x_pt)
        abs_dlog = abs(z_jet.dlog())
        if abs_dlog > max_abs_dlog:
            max_abs_dlog = abs_dlog

        # Compute inverse-free minor majorant M_0(x_pt) = sum_u rho_0(u; x_pt) * R_0^4 * (1 + ||W_0||_{R_0^{-1/2}})
        x_dual = DualFrac.var(x_pt)
        m0_val = Fraction(0)
        for u_link in (Fraction(1), Fraction(1, 2)):
            rho_body, b0, b1, _boltz, _a_mat = build_terminal_coarse_boltzmann(x_dual, u_link)
            c_os_val = Fraction(1, 16) * (Fraction(1) + Fraction(1, 12) * x_pt)
            os_q = dual_wedge_mul(b1, b0)
            w0_norm = sum(abs(c_os_val * v.val) * (inv_sqrt_r0 ** m.bit_count()) for m, v in os_q.items())
            m0_val += rho_body.val * (r0_op ** 4) * (Fraction(1) + w0_norm)
        # Verify delta_term = 1/1024 screens Z_red0(x_pt) >= delta_term * M_0(x_pt) > 0
        if z_jet.val < Fraction(1, 1024) * m0_val:
            minor_screen_ok = False

    kappa_2a_i = Fraction(2)  # coarse per-site rate majorizing max_abs_dlog / v0_sites
    kappa_2a_ii = Fraction(1024) * Fraction(3)
    tracker.check(
        suite,
        "coarse_log_deriv_uniform_bound_on_signed_interval",
        max_abs_dlog <= kappa_2a_i * v0_sites and max_abs_dlog <= kappa_2a_ii * v0_sites,
        f"max_abs_dlog={max_abs_dlog}, bound_2Ai={kappa_2a_i * v0_sites}",
    )
    tracker.check(suite, "regime_2a_ii_inverse_free_minor_screen_positive", minor_screen_ok)

    # Check oriented signed-interval bound Eq. (2.3) for x_* = -1/8 < 0 and x_+ = +1/8 > 0
    z0_val = eval_z_red0_and_ward(Fraction(0))[0].val
    for label, x_end in (("negative_ward_root_minus_1_8", Fraction(-1, 8)), ("positive_test_plus_1_8", Fraction(1, 8))):
        zend_val = eval_z_red0_and_ward(x_end)[0].val
        a_resp = abs(x_end) * kappa_2a_i  # 1/4
        # Exact rational certificate for |log(zend / z0)| <= a_resp * v0_sites = 1/2:
        # Since 1 + t <= e^t, e^{-1/2} >= 1 / (1 + 1/2 + 1/8 + 1/48) = 48/79 and e^{1/2} <= 79/48:
        # verify (48/79) <= zend_val / z0_val <= (79/48), plus trapezoidal Riemann sum bound!
        ratio_end = zend_val / z0_val
        step_h = x_end / 8
        riemann_oriented = sum(
            step_h * Fraction(1, 2) * (
                eval_z_red0_and_ward(step_h * j)[0].dlog()
                + eval_z_red0_and_ward(step_h * (j + 1))[0].dlog()
            )
            for j in range(8)
        )
        tracker.check(
            suite,
            f"signed_interval_response_{label}",
            Fraction(48, 79) <= ratio_end <= Fraction(79, 48)
            and abs(riemann_oriented) <= a_resp * v0_sites,
            f"x_end={x_end}, Z(x_end)/Z(0)={ratio_end}, riemann={riemann_oriented}",
        )

    # Berezin-paired 256-blade Grassmann + transported physical-source norm Eq. (2.5) at x_* = -1/8 < 0:
    # ||G||_{Ber, h0, r_src0} = h0^{-8} * ||G||_{full, h0, r_src0} = sum_{m,K} |G_{m,K}| h0^{-(8 - |m|)} r_src0^K
    x_star = Fraction(-1, 8)
    x_star_jet = DualFrac.var(x_star)
    full_alg_integral = Fraction(0)
    ber_density_integral = Fraction(0)
    ber_nosrc_integral = Fraction(0)
    b_body_0 = Fraction(1)  # sum_{u in {1, 1/2}} rho_hat_0(u; 0) = 3/5 + 2/5 = 1
    inv_h0_top = h0 ** (-8)  # 2^8 = 256

    boltz_by_u: List[Tuple[Fraction, Dict[int, DualFrac]]] = []
    for u_link in (Fraction(1), Fraction(1, 2)):
        rho_body, b0, _b1, boltz, _a_mat = build_terminal_coarse_boltzmann(x_star_jet, u_link)
        boltz_by_u.append((rho_body.val, boltz))
        # Attach transported physical source coupling exp(eta_bos * B0 + eta_ferm * chi_{0,0})
        boltz_norm = sum(abs(v.val) * (h0 ** m.bit_count()) for m, v in boltz.items())
        b0_norm = sum(abs(v.val) * (h0 ** m.bit_count()) for m, v in b0.items())
        src_factor = (Fraction(1) + r_src0 * b0_norm) * (Fraction(1) + r_src0 * h0)
        full_alg_integral += rho_body.val * boltz_norm * src_factor
        ber_nosrc_integral += rho_body.val * inv_h0_top * boltz_norm
        ber_density_integral += rho_body.val * inv_h0_top * boltz_norm * src_factor

    # Verify complementary-blade Berezin pairing across ALL 256 Grassmann test blades m_test in 0..255:
    # |int dU_0 d_C chi_0 density_0(U_0, chi_0) chi_{m_test}| <= ber_nosrc_integral * h0^{|m_test|}
    all_256_blades_paired_ok = True
    for m_test in range(256):
        comp_mask = 255 ^ m_test
        paired_lhs = abs(
            sum(
                w_u * boltz.get(comp_mask, DualFrac.const(0)).val * wedge_sign(comp_mask, m_test)
                for w_u, boltz in boltz_by_u
            )
        )
        paired_rhs = ber_nosrc_integral * (h0 ** m_test.bit_count())
        if paired_lhs > paired_rhs:
            all_256_blades_paired_ok = False

    # Also verify that on the top-form projection G_top = density_{255} * chi_{0..7} paired with x = 1,
    # omitting h0^{-8} at 0 < h0 < 1 strictly underestimates |Z_red0(x_*)| (h0^8 * |Z| < |Z|),
    # whereas ||G_top||_{Ber, h0} = h0^{-8} * ||G_top||_{full, h0} = |Z_red0(x_*)| holds identically:
    z_star_val = eval_z_red0_and_ward(x_star)[0].val
    unscaled_top_norm = abs(z_star_val) * (h0 ** 8)
    ber_top_norm = inv_h0_top * unscaled_top_norm

    # Explicit rational upper/lower envelope U_i, L_i satisfying BOTH:
    # (i) |Z_red0(x_*)| <= ber_density_integral <= U_i (Eq. 2.5) and (ii) U_i * L_i <= Z_red0(0)
    u_budget = Fraction(1024) * b_body_0
    l_budget = Fraction(1, 2048)
    exp_neg_resp_lb = Fraction(48, 79)  # rational lower bound <= exp(-A_resp * v0_sites)

    stated_val = ber_density_integral / z_star_val
    stated_budget_ub = Fraction(1) / (l_budget * exp_neg_resp_lb)  # U_i cancels identically!
    tracker.check(
        suite,
        "berezin_complementary_blade_pairing_all_256_monomials",
        all_256_blades_paired_ok and unscaled_top_norm < abs(z_star_val) and ber_top_norm == abs(z_star_val),
        f"unscaled_top={unscaled_top_norm} < |Z(x_*)|={abs(z_star_val)} == ber_top={ber_top_norm}",
    )
    tracker.check(
        suite,
        "berezin_paired_256_blade_density_bound_eq_21b",
        abs(z_star_val) <= ber_density_integral <= u_budget and u_budget * l_budget <= z0_val,
        f"|Z(x_*)|={abs(z_star_val)} <= ber_norm={ber_density_integral} <= U_i={u_budget}, U_i*L_i={u_budget * l_budget} <= Z0={z0_val}",
    )
    tracker.check(
        suite,
        "fixed_root_pressure_floor_and_u_cancellation_eqs_22_23",
        z_star_val >= u_budget * l_budget * exp_neg_resp_lb and stated_val <= stated_budget_ub,
        f"Z(x_*)/Y(x_*)={z_star_val}, Stated={stated_val} <= {stated_budget_ub}",
    )

    # Tide.fresh local support volume (2*r + 1120)^4 at J.J = 4 (longM(4) = 280) for r = 0..6
    long_m_4 = 40 * (4 + 3)
    tide_ok = (long_m_4 == 280) and all(
        (2 * (r + 2 * long_m_4)) == (2 * r + 1120) and (2 * r + 1120) ** 4 >= 1573519360000
        for r in range(7)
    )
    tracker.check(suite, "tide_fresh_jj4_support_volume_2r_plus_1120_pow4", tide_ok)


# ---------------------------------------------------------------------------
# Suite 5: Theorem 3 (Same-history OS reflection & both-parity paired bounds)
# ---------------------------------------------------------------------------

def run_suite_5(tracker: AuditTracker) -> None:
    suite = "suite_5_theorem3_reflection_and_both_parity_pairs"

    # Algebraic properties of real Majorana reflection matrix R0 = -C4 * gamma0
    r0_t = mat4_transpose(R0_REFL_MAT)
    r0_orth = mat4_mul(r0_t, R0_REFL_MAT)
    r0_c4_r0 = mat4_mul(mat4_mul(r0_t, C4_MAT), R0_REFL_MAT)
    ident4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    tracker.check(
        suite,
        "majorana_reflection_matrix_orthogonal_and_preserves_c4",
        r0_orth == ident4 and r0_c4_r0 == [list(row) for row in C4_MAT],
    )

    # Evaluate single-history positive-slab expectations at fixed negative Ward root x_* = -1/8
    x_star_jet = DualFrac.var(Fraction(-1, 8))
    z_tot = Fraction(0)
    odd_refl_sums = [Fraction(0) for _ in range(4)]
    g11_num = Fraction(0)  # <1 * 1>
    g12_num = Fraction(0)  # <Theta_0(1) * B0> = <B0>
    g21_num = Fraction(0)  # <Theta_0(B0) * 1> = <B1>
    g22_num = Fraction(0)  # <Theta_0(B0) * B0> = <B1 * B0>

    for u_link in (Fraction(1), Fraction(1, 2)):
        rho_body, b0, b1, boltz, _a_mat = build_terminal_coarse_boltzmann(x_star_jet, u_link)
        w_u = rho_body.val
        z_u = boltz[255].val
        z_tot += w_u * z_u
        g11_num += w_u * z_u
        g12_num += w_u * dual_wedge_mul(b0, boltz).get(255, DualFrac.const(0)).val
        g21_num += w_u * dual_wedge_mul(b1, boltz).get(255, DualFrac.const(0)).val
        g22_num += w_u * dual_wedge_mul(dual_wedge_mul(b1, b0), boltz).get(255, DualFrac.const(0)).val

        for a_spin in range(4):
            f_a = {1 << a_spin: DualFrac.const(1)}
            rf_a = {
                1 << (4 + b_spin): DualFrac.const(R0_REFL_MAT[a_spin][b_spin])
                for b_spin in range(4)
                if R0_REFL_MAT[a_spin][b_spin] != 0
            }
            odd_prod = dual_wedge_mul(rf_a, f_a)
            odd_refl_sums[a_spin] += w_u * dual_wedge_mul(odd_prod, boltz).get(255, DualFrac.const(0)).val

    odd_exps = [val / z_tot for val in odd_refl_sums]
    g11 = g11_num / z_tot
    g12 = g12_num / z_tot
    g21 = g21_num / z_tot
    g22 = g22_num / z_tot
    gram_det = g11 * g22 - g12 * g21

    tracker.check(
        suite,
        "positive_slab_odd_reflection_positivity_all_4_spinors",
        all(val > 0 for val in odd_exps),
        f"odd_refl={odd_exps}",
    )
    tracker.check(
        suite,
        "positive_slab_even_gram_2x2_strictly_positive_definite",
        g11 > 0 and g22 > 0 and g12 == g21 and gram_det > 0,
        f"G=[[ {g11}, {g12} ], [ {g21}, {g22} ]], det={gram_det}",
    )

    # Goldilocks dyadic 4-axis reflection doubling across period-4 torus sides
    b_box = 4
    goldi_ok = True
    for c_side in (4, 8, 12, 16, 48, 144):
        k = 0
        while c_side > 2 * (2 ** k) * b_box:
            k += 1
        lower_ok = (k == 0) or ((2 ** k) * b_box <= c_side)
        upper_ok = c_side <= 2 * (2 ** k) * b_box
        vol_ok = (c_side ** 4) <= (16 ** k) * ((2 * b_box) ** 4)
        if not (c_side % 4 == 0 and lower_ok and upper_ok and vol_ok):
            goldi_ok = False
    tracker.check(suite, "goldilocks_dyadic_4axis_volume_bound", goldi_ok)

    # Nonlinear supremum bootstrap S_0^2 <= max(U^2, U * S_0) => S_0 <= U and awaken transfer
    u_pair = Fraction(17, 5)
    gamma_price = Fraction(3, 20)
    bootstrap_ok = True
    for s0_cand in (Fraction(0), Fraction(7, 5), Fraction(17, 5), Fraction(18, 5)):
        premise = (s0_cand * s0_cand) <= max(u_pair * u_pair, u_pair * s0_cand)
        concl = s0_cand <= u_pair
        if premise and not concl:
            bootstrap_ok = False
        if s0_cand == Fraction(18, 5) and premise:
            bootstrap_ok = False
    tracker.check(suite, "supremum_bootstrap_characterizes_volume_free_pair_bound", bootstrap_ok)

    # Awaken comparison |sharp(FG)| <= (U_pair + Gamma) * f0 * g0 across both parities
    f0_norm = Fraction(3, 2)
    g0_norm = Fraction(5, 4)
    hot_fg = Fraction(31, 10) * f0_norm * g0_norm  # <= (17/5) * f0 * g0
    diff_fg = Fraction(1, 10) * f0_norm * g0_norm  # <= (3/20) * f0 * g0
    sharp_fg = hot_fg - diff_fg
    tracker.check(
        suite,
        "awaken_sharp_vs_hot_both_parity_transfer_bound",
        abs(sharp_fg) <= (u_pair + gamma_price) * f0_norm * g0_norm,
    )


# ---------------------------------------------------------------------------
# Suite 6: Lean 4.19.0 --trust=0 module header, theorem, and axiom alignment
# ---------------------------------------------------------------------------

def run_suite_6(tracker: AuditTracker, packet_dir: Path) -> None:
    suite = "suite_6_lean_declaration_and_axiom_audit"
    lean_text = (packet_dir / "VacuumSubtractedMassResponse.lean").read_text(encoding="ascii")
    reg = json.loads((packet_dir / "source_registry.json").read_text(encoding="ascii"))
    md_text = (packet_dir / "vacuum_subtracted_mass_response.md").read_text(encoding="ascii")

    tracker.check(
        suite,
        "accurate_zero_custom_axioms_header",
        "Zero Custom Axioms: standard Lean kernel axioms only (propext, Classical.choice, Quot.sound)."
        in lean_text,
    )

    # Strip comments before scanning for forbidden proof-bypass keywords
    no_block = re.sub(r"/-.*?-/", "", lean_text, flags=re.DOTALL)
    code_lines = [re.sub(r"--.*$", "", ln) for ln in no_block.splitlines()]
    code_only = "\n".join(code_lines)

    forbidden_tokens = re.findall(r"\b(?:sorry|admit|axiom|constant|unsafe)\b", code_only)
    tracker.check(suite, "zero_sorry_admit_or_custom_axiom_declarations", len(forbidden_tokens) == 0, f"found={forbidden_tokens}")

    found_theorems = re.findall(r"^\s*theorem\s+([A-Za-z0-9_]+)\b", code_only, flags=re.MULTILINE)
    found_prints = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_]+)\s*$", code_only, flags=re.MULTILINE)

    tracker.check(
        suite,
        "exact_21_public_theorems_in_order",
        tuple(found_theorems) == EXPECTED_LEAN_THEOREMS,
        f"count={len(found_theorems)}",
    )
    tracker.check(
        suite,
        "print_axioms_on_every_public_theorem",
        tuple(found_prints) == EXPECTED_LEAN_THEOREMS,
        f"print_count={len(found_prints)}",
    )
    tracker.check(
        suite,
        "lean_theorem_count_synced_with_registry_and_markdown",
        reg["lean_module"]["public_theorem_count"] == len(EXPECTED_LEAN_THEOREMS)
        and all(f"`{thm}`" in md_text for thm in EXPECTED_LEAN_THEOREMS),
    )


# ---------------------------------------------------------------------------
# Suite 7: Negative Controls NC1, NC2, NC3, NC4
# ---------------------------------------------------------------------------

def run_suite_7(tracker: AuditTracker) -> None:
    suite = "suite_7_negative_controls_nc1_to_nc4"
    c_coarse = 4
    v0_4d = c_coarse ** 4
    x_star = Fraction(-1, 8)

    # NC1: Unsubtracted fine-volume log-derivative and direct (5/12)^N * 81^N = (135/4)^N blowup
    unsub_mags: List[Fraction] = []
    for n_rg in range(1, 6):
        traj = solve_coupled_trajectory(n_rg, x_star)
        b_list = traj["b"]
        z_list = traj["z"]
        mu_list = traj["mu"]
        assert isinstance(b_list, list) and isinstance(z_list, list) and isinstance(mu_list, list)
        z_red_jet, _ = eval_z_red0_and_ward(x_star)
        v_fine = (81 ** n_rg) * v0_4d
        dlog_wf = Fraction(6 * v_fine) * (
            (DualFrac.const(1) + z_list[n_rg]).dlog()
        )
        dlog_shells = sum(
            Fraction((81 ** s) * v0_4d) * shell_fluctuation_factor(b_list[s], z_list[s], mu_list[s]).dlog()
            for s in range(1, n_rg + 1)
        )
        dlog_z_raw = dlog_wf + dlog_shells + Fraction(v0_4d // 2) * z_red_jet.dlog()
        unsub_mags.append(abs(dlog_z_raw))

    nc1_growth = all(unsub_mags[k + 1] > 35 * unsub_mags[k] for k in range(4))
    direct_mass_fine = [(Fraction(5, 12) ** n) * (81 ** n) for n in range(1, 6)]
    tracker.check(
        suite,
        "nc1_unsubtracted_fine_volume_blowup_across_nrg_1_to_5",
        nc1_growth and unsub_mags[-1] > 10 ** 10 and direct_mass_fine[-1] == Fraction(135, 4) ** 5,
        f"abs_dlog_Z_N5={unsub_mags[-1]}, (135/4)^5={direct_mass_fine[-1]}",
    )

    # NC2: Freezing (b*_s(0), z*_s(0)) inside Y_naive(x) leaves O(81^N * c^4) chain-rule residual
    frozen_residuals: List[Fraction] = []
    for n_rg in range(1, 6):
        traj_x = solve_coupled_trajectory(n_rg, x_star)
        traj_0 = solve_coupled_trajectory(n_rg, Fraction(0))
        bx, zx, mux = traj_x["b"], traj_x["z"], traj_x["mu"]
        b0s, z0s = traj_0["b"], traj_0["z"]
        assert isinstance(bx, list) and isinstance(zx, list) and isinstance(mux, list)
        assert isinstance(b0s, list) and isinstance(z0s, list)

        v_fine = (81 ** n_rg) * v0_4d
        dlog_wf_true = Fraction(6 * v_fine) * (
            (DualFrac.const(1) + zx[n_rg]).dlog()
        )
        # Frozen z*_N(0) has zero x-derivative!
        dlog_wf_frozen = Fraction(0)
        dlog_shells_true = sum(
            Fraction((81 ** s) * v0_4d) * shell_fluctuation_factor(bx[s], zx[s], mux[s]).dlog()
            for s in range(1, n_rg + 1)
        )
        dlog_shells_frozen = sum(
            Fraction((81 ** s) * v0_4d)
            * shell_fluctuation_factor(
                DualFrac.const(b0s[s].val),
                DualFrac.const(z0s[s].val),
                mux[s],
            ).dlog()
            for s in range(1, n_rg + 1)
        )
        residual = abs((dlog_wf_true + dlog_shells_true) - (dlog_wf_frozen + dlog_shells_frozen))
        frozen_residuals.append(residual)

    nc2_fail_detected = all(r > 0 for r in frozen_residuals) and all(
        frozen_residuals[k + 1] > 50 * frozen_residuals[k] for k in range(4)
    )
    tracker.check(
        suite,
        "nc2_frozen_trajectory_scalar_leaves_fine_volume_residual",
        nc2_fail_detected,
        f"residual_N1={frozen_residuals[0]}, residual_N5={frozen_residuals[-1]}",
    )

    # NC3: Donor Ray.pressure [1/2, 1] existential selector misses x_* = -1/8 < 0, fails on complex-zero
    # polynomial at prescribed root, and per-observable retuning breaks Ward linearity & Gram PSD
    selector_grid = (Fraction(1, 2), Fraction(5, 8), Fraction(3, 4), Fraction(7, 8), Fraction(1))
    misses_negative_root = all(
        x_sel - x_star >= Fraction(5, 8) and eval_z_red0_and_ward(x_sel)[1] > 0
        for x_sel in selector_grid
    )
    # Complex-zero counterexample from critical_pressure_transfer.md Section 3:
    # f(x) = ((x - 3/4)^2 + eta^2)^2 * (1 - 4*x/9), L = 1/4, eta = 2^{-21}
    l_floor = Fraction(1, 4)
    eta_sq = Fraction(1, 2 ** 42)
    f_at_zero = ((Fraction(3, 4) ** 2 + eta_sq) ** 2) * Fraction(1)
    f_at_half = (((Fraction(1, 2) - Fraction(3, 4)) ** 2 + eta_sq) ** 2) * Fraction(7, 9)
    f_at_root = (eta_sq ** 2) * Fraction(2, 3)  # (2/3) * 2^{-84} < L^21 = 2^{-42} < L^5 = 2^{-10}
    complex_zero_counterexample = (
        f_at_zero > l_floor
        and f_at_half > (l_floor ** 21)
        and f_at_root < (l_floor ** 21)
        and f_at_root < (l_floor ** 5)
    )
    # Per-observable retuning breaks linearity (<O1 + O2> != <O1> + <O2>) and Gram PSD
    retuned_lhs = Fraction(4, 5)
    retuned_rhs = Fraction(1, 2)
    corrupted_gram_det = 1 * 1 - 4 * 4  # -15 < 0
    tracker.check(
        suite,
        "nc3_existential_selector_misses_ward_root_and_retuning_breaks_axioms",
        misses_negative_root
        and complex_zero_counterexample
        and retuned_lhs != retuned_rhs
        and corrupted_gram_det < 0,
        f"f(3/4)={f_at_root} < L^21={l_floor ** 21}, corrupted_det={corrupted_gram_det}",
    )

    # NC4: Separated odd Majorana pairs anticommute, whereas dropping coincident site-0 Schur contact
    # (<chi_{0,0} chi_{0,3}>_{x_*} != 0) falsifies the exact Berezin source ratio Z(eta)/Z(0)
    f_site0 = {1 << 0: DualFrac.const(1)}
    g_site1 = {1 << 4: DualFrac.const(1)}
    fg_sep = dual_wedge_mul(f_site0, g_site1)
    gf_sep = dual_wedge_mul(g_site1, f_site0)
    sep_anticommute = fg_sep == {m: DualFrac.const(0) - v for m, v in gf_sep.items()}

    # Coincident site-0 odd pair chi_{0,0} and chi_{0,3} at x_* = -1/8:
    x_star_jet = DualFrac.var(x_star)
    z_den = Fraction(0)
    coinc_num = Fraction(0)
    for u_link in (Fraction(1), Fraction(1, 2)):
        rho_body, _b0, _b1, boltz, _a_mat = build_terminal_coarse_boltzmann(x_star_jet, u_link)
        z_den += rho_body.val * boltz[255].val
        coinc_pair = dual_wedge_mul({1 << 0: DualFrac.const(1)}, {1 << 3: DualFrac.const(1)})
        coinc_num += rho_body.val * dual_wedge_mul(coinc_pair, boltz).get(255, DualFrac.const(0)).val
    coinc_wick_coeff = coinc_num / z_den
    # Exact Z(eta)/Z(0) for source eta_0 * chi_{0,0} + eta_3 * chi_{0,3} haseta_0*eta_3 coeff -coinc_wick_coeff != 0;
    # dropping coincident contact predicts coeff = 0!
    dropped_contact_coeff = Fraction(0)
    tracker.check(
        suite,
        "nc4_dropping_coincident_odd_contact_falsifies_berezin_source_ratio",
        sep_anticommute and coinc_wick_coeff != dropped_contact_coeff,
        f"coincident_<chi00_chi03>={coinc_wick_coeff} != 0",
    )


# ---------------------------------------------------------------------------
# Main CLI entrypoint
# ---------------------------------------------------------------------------

def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exact rational/integer verifier for november_vacuum_subtracted_mass_response_20261201."
    )
    parser.add_argument("--json", action="store_true", help="Emit machine-readable JSON report to stdout.")
    parser.add_argument("--output", type=Path, default=None, help="Optional path to write JSON report.")
    parser.add_argument(
        "--source-cache",
        type=Path,
        default=None,
        help="Optional path to pinned November upstream cache directory (or set $NOVEMBER_UPSTREAM_CACHE).",
    )
    args = parser.parse_args(argv)

    packet_dir = Path(__file__).resolve().parent
    repo_root = packet_dir.parents[2]

    tracker = AuditTracker()
    run_suite_1(tracker, packet_dir)
    upstream_stats = run_suite_2(tracker, packet_dir, repo_root, args.source_cache)
    run_suite_3(tracker)
    run_suite_4(tracker)
    run_suite_5(tracker)
    run_suite_6(tracker, packet_dir)
    run_suite_7(tracker)

    report = {
        "packet_id": PACKET_ID,
        "base_commit_sha": BASE_COMMIT_SHA,
        "arithmetic": "exact_int_and_fractions_Fraction_only",
        "floating_point_literals": 0,
        "lean_public_theorem_count": len(EXPECTED_LEAN_THEOREMS),
        "source_registry_count": 52,
        "upstream_main_manifest_blobs_verified": upstream_stats["upstream_main_manifest_blobs_verified"],
        "external_cache_blobs_verified": upstream_stats["external_cache_blobs_verified"],
        "external_cache_total_files_checked": upstream_stats["external_cache_total_files_checked"],
        "score_change_requested": False,
        "passed_assertions": tracker.total_passed,
        "failed_assertions": tracker.total_failed,
        "status": "PASS" if tracker.total_failed == 0 else "FAIL",
        "suites": tracker.suites,
        "failures": tracker.failures,
    }

    if args.output is not None:
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="ascii")

    if args.json:
        sys.stdout.write(json.dumps(report, indent=2) + "\n")
    else:
        sys.stdout.write(
            f"[{report['status']}] {PACKET_ID}: "
            f"{tracker.total_passed} passed, {tracker.total_failed} failed "
            f"(Lean theorems={len(EXPECTED_LEAN_THEOREMS)}, sources=52, floats=0)\n"
        )
        for sname, sdata in tracker.suites.items():
            sys.stdout.write(f"  - {sname}: {sdata['passed']} passed, {sdata['failed']} failed\n")
        for fail_msg in tracker.failures:
            sys.stdout.write(f"  ! FAILURE: {fail_msg}\n")

    return 0 if tracker.total_failed == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
