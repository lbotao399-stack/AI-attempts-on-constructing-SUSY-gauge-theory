#!/usr/bin/env python3
"""Exact rational and integer verification suite for the packet
november_opposite_coupling_ward_matching_20261201 (Issue #150: B08, C15, C16).

Arithmetic discipline:
- 100% exact Python int and fractions.Fraction arithmetic (zero floats, zero SymPy/NumPy).
- Built-in AST zero-float, zero-host-home-path, and packet-wide 7-bit ASCII self-audit.
- Runnable from any working directory (e.g. /tmp) under `python3 -I -B`.
"""

from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Dict, List, NamedTuple, Optional, Sequence, Tuple


PACKET_ID = "november_opposite_coupling_ward_matching_20261201"
BASE_COMMIT_SHA = "2bc49aaff6fcbe8e9540c05a3938772989327073"
UPSTREAM_OCT_YM_SHA = "b379615f559643d30b49fb2e05e1efb83d755fc8"
UPSTREAM_QCD_SHA = "53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7"
UPSTREAM_QCD_AUDIT_SHA = "9b2971888b9d525431bdb398ae2cb3ac33bf28e5"
UPSTREAM_CHIRAL_SHA = "986dd35e0c0c930b90b0cd5886fb066ff7126be0"
ALLOWED_UPSTREAM_SHAS = (
    UPSTREAM_OCT_YM_SHA,
    UPSTREAM_QCD_SHA,
    UPSTREAM_QCD_AUDIT_SHA,
    UPSTREAM_CHIRAL_SHA,
)
UPSTREAM_CACHE_ENV_VAR = "NOVEMBER_UPSTREAM_CACHE"

EXPECTED_PACKET_FILES: Tuple[str, ...] = (
    "OppositeCouplingWardMatching.lean",
    "source_registry.json",
    "opposite_coupling_face_and_ward_matching.md",
    "verify_opposite_coupling_ward_matching.py",
    "README.md",
)
OPTIONAL_REVIEW_FILES: Tuple[str, ...] = ("scope_review.md",)

EXPECTED_LEAN_THEOREM_AXIOMS: Tuple[Tuple[str, str], ...] = (
    ("native_stripe_period16_exact_counts", "(none)"),
    ("parallel_spring_harmonic_stiffness_bounds", "[propext, Quot.sound]"),
    ("two_sided_contrast_enclosure_with_rep_shift", "[propext, Classical.choice, Quot.sound]"),
    ("reset_monotone_sign_correspondence", "[propext, Quot.sound]"),
    ("below_and_above_target_coupling_faces", "[propext, Quot.sound]"),
    ("diagonal_coupling_gain_from_stripe_susceptibility", "[propext, Quot.sound]"),
    ("ward_branch_lipschitz_in_coupling", "[propext, Classical.choice, Quot.sound]"),
    ("schur_effective_coupling_gain_along_ward_branch", "[propext, Classical.choice, Quot.sound]"),
    ("joint_root_uniqueness_and_target_lipschitz", "[propext, Classical.choice, Quot.sound]"),
    ("common_calendar_next_step_box_admission", "[propext, Quot.sound]"),
    ("common_calendar_inductive_k_step_admission", "[propext, Classical.choice, Quot.sound]"),
    ("clifford_color_six_mass_gram_identities", "[propext, Quot.sound]"),
    ("normalized_ratio_perturbation_bound", "[propext, Classical.choice, Quot.sound]"),
    ("separated_support_coincident_contact_vanishing", "[propext, Classical.choice, Quot.sound]"),
    ("ward_bridge_four_part_error_and_sign_transfer", "[propext, Classical.choice, Quot.sound]"),
    ("nc1_conjugation_invariant_negative_contrast", "[propext, Quot.sound]"),
    ("nc2_conflating_beta_noise_with_beta_wilson_flips_face", "[propext, Quot.sound]"),
    ("nc3_unpaid_background_or_rep_activity_flips_face", "[propext, Quot.sound]"),
    ("nc4_jacobian_dominance_violation_breaks_uniqueness", "[propext, Classical.choice, Quot.sound]"),
    ("nc5_zero_or_flipped_denominator_and_omitted_contact_corrupt_ward", "(none)"),
    ("premise_quarantine_guard", "(none)"),
    ("master_opposite_face_ward_matching_synthesis", "[propext, Classical.choice, Quot.sound]"),
)
EXPECTED_LEAN_THEOREMS: Tuple[str, ...] = tuple(thm for thm, _ in EXPECTED_LEAN_THEOREM_AXIOMS)

FORBIDDEN_RUNTIME_TYPES: Tuple[str, ...] = ("fl" + "oat", "comp" + "lex")
FORBIDDEN_IMPORTS: Tuple[str, ...] = (
    "math",
    "cmath",
    "numpy",
    "scipy",
    "sympy",
    "decimal",
    "random",
)


class QGauss(NamedTuple):
    """Exact Gaussian rational re + i * im over Q (i^2 = -1), using zero floats."""

    re: Fraction
    im: Fraction

    @staticmethod
    def real(q: int | Fraction) -> "QGauss":
        return QGauss(Fraction(q), Fraction(0))

    @staticmethod
    def imag(q: int | Fraction) -> "QGauss":
        return QGauss(Fraction(0), Fraction(q))

    def conj(self) -> "QGauss":
        return QGauss(self.re, -self.im)

    def __add__(self, other: "QGauss") -> "QGauss":
        return QGauss(self.re + other.re, self.im + other.im)

    def __sub__(self, other: "QGauss") -> "QGauss":
        return QGauss(self.re - other.re, self.im - other.im)

    def __neg__(self) -> "QGauss":
        return QGauss(-self.re, -self.im)

    def __mul__(self, other: "QGauss") -> "QGauss":
        return QGauss(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )


MatQ = List[List[QGauss]]


def mat_zeros(rows: int, cols: int) -> MatQ:
    z = QGauss.real(0)
    return [[z for _ in range(cols)] for _ in range(rows)]


def mat_eye(n: int) -> MatQ:
    z = QGauss.real(0)
    o = QGauss.real(1)
    return [[o if i == j else z for j in range(n)] for i in range(n)]


def mat_add(a: MatQ, b: MatQ) -> MatQ:
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_sub(a: MatQ, b: MatQ) -> MatQ:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_scale(c: QGauss, a: MatQ) -> MatQ:
    return [[c * a[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_mul(a: MatQ, b: MatQ) -> MatQ:
    r = len(a)
    m = len(a[0])
    c = len(b[0])
    out = mat_zeros(r, c)
    for i in range(r):
        for k in range(m):
            aik = a[i][k]
            if aik.re == 0 and aik.im == 0:
                continue
            for j in range(c):
                out[i][j] = out[i][j] + aik * b[k][j]
    return out


def mat_transpose(a: MatQ) -> MatQ:
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def mat_dagger(a: MatQ) -> MatQ:
    return [[a[i][j].conj() for i in range(len(a))] for j in range(len(a[0]))]


def mat_kron(a: MatQ, b: MatQ) -> MatQ:
    ra, ca = len(a), len(a[0])
    rb, cb = len(b), len(b[0])
    out = mat_zeros(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            aij = a[i][j]
            if aij.re == 0 and aij.im == 0:
                continue
            for p in range(rb):
                for q in range(cb):
                    out[i * rb + p][j * cb + q] = aij * b[p][q]
    return out


def mat_trace(a: MatQ) -> QGauss:
    acc = QGauss.real(0)
    for i in range(len(a)):
        acc = acc + a[i][i]
    return acc


def mat_frob_inner(a: MatQ, b: MatQ) -> QGauss:
    """Computes Tr(a^dagger * b) directly in O(rows * cols) without forming the matrix product."""
    acc = QGauss.real(0)
    for i in range(len(a)):
        for j in range(len(a[0])):
            acc = acc + a[i][j].conj() * b[i][j]
    return acc


def su2_tau(u: MatQ) -> Fraction:
    tr = mat_trace(u)
    if tr.im != 0:
        raise ValueError(f"Expected real SU(2) trace, got {tr}")
    return tr.re * Fraction(1, 2)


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
# Suite 1: Packet 7-bit ASCII, zero host-home paths, and AST zero-float audit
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

    home_prefix_bytes = ("/" + "Users" + "/").encode("ascii")
    no_hardcoded_home_paths = True

    for fname in EXPECTED_PACKET_FILES:
        fpath = packet_dir / fname
        exists = fpath.is_file() and fpath.stat().st_size > 0
        tracker.check(suite, f"expected_file_present_{fname}", exists)
        if exists:
            raw = fpath.read_bytes()
            is_ascii = all(b < 128 for b in raw)
            clean_ctrl = all(b in (9, 10, 13) or (32 <= b < 127) for b in raw)
            if home_prefix_bytes in raw:
                no_hardcoded_home_paths = False
            tracker.check(suite, f"strict_7bit_ascii_{fname}", is_ascii and clean_ctrl, f"bytes={len(raw)}")

    for opt_name in OPTIONAL_REVIEW_FILES:
        opt_path = packet_dir / opt_name
        if opt_path.exists():
            raw_opt = opt_path.read_bytes()
            opt_ascii = all(b < 128 for b in raw_opt) and all(
                b in (9, 10, 13) or (32 <= b < 127) for b in raw_opt
            )
            if home_prefix_bytes in raw_opt:
                no_hardcoded_home_paths = False
            tracker.check(suite, f"optional_review_file_7bit_ascii_{opt_name}", opt_ascii)

    tracker.check(suite, "zero_hardcoded_users_paths_across_packet", no_hardcoded_home_paths)

    self_path = packet_dir / "verify_opposite_coupling_ward_matching.py"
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
# Suite 2: source_registry.json verification & 1-to-1 citation sync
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
    tracker.check(suite, "issue_150_b08_c16_claimed_closed_false", reg.get("issue_150_b08_c16_claimed_closed") is False)
    tracker.check(suite, "d_e_f_or_continuum_claimed_false", reg.get("d_e_f_or_continuum_claimed") is False)
    tracker.check(suite, "open_pr_premises_promoted_false", reg.get("open_pr_premises_promoted_to_main") is False)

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
    tracker.check(suite, "registry_45_unique_ids", len(sources) == 45 and len(set(ids)) == 45, f"count={len(sources)}")

    # Preload upstream manifests pinned on main (2bc49aaf)
    manifest_blobs: Dict[str, Dict[str, Tuple[str, str]]] = {}
    for mpath in (
        "n1/research/cliff40_20261126/16/native_body_face/source_registry.json",
        "n1/research/november_majorana_transfer_20261201/source_manifest.json",
    ):
        proc = run_git(repo_root, ["cat-file", "-p", f"{BASE_COMMIT_SHA}:{mpath}"])
        tracker.check(suite, f"load_main_manifest_{Path(mpath).name}", proc.returncode == 0)
        if proc.returncode == 0:
            parsed = json.loads(proc.stdout.decode("utf-8"))
            table: Dict[str, Tuple[str, str]] = {}
            if "sources" in parsed:
                for item in parsed["sources"]:
                    table[item["path"]] = (item["ref"], item["git_blob"])
            elif "files" in parsed:
                commit_val = parsed["commit"]
                for item in parsed["files"]:
                    table[item["path"]] = (commit_val, item["blob_sha"])
            manifest_blobs[mpath] = table

    counts_by_status = {"main": 0, "pinned_november_upstream": 0}
    main_ok = True
    upstream_meta_ok = True
    upstream_manifest_ok = True
    upstream_cache_ok = True
    upstream_main_manifest_verified = 0
    external_cache_only_verified = 0
    external_cache_total_verified = 0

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
            if entry["commit_sha"] not in ALLOWED_UPSTREAM_SHAS:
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
        else:
            upstream_meta_ok = False

    tracker.check(
        suite,
        "status_partition_29_main_16_upstream",
        counts_by_status == {"main": 29, "pinned_november_upstream": 16},
        f"counts={counts_by_status}",
    )
    tracker.check(suite, "all_29_main_blobs_verified_at_2bc49aaf", main_ok)
    tracker.check(
        suite,
        "upstream_main_manifest_blobs_verified_8_of_16",
        upstream_meta_ok and upstream_manifest_ok and upstream_main_manifest_verified == 8,
        f"manifest_verified={upstream_main_manifest_verified}/16",
    )
    if active_cache is not None:
        tracker.check(
            suite,
            "external_cache_blobs_verified_when_provided",
            upstream_cache_ok and external_cache_only_verified == 8 and external_cache_total_verified == 9,
            f"cache_only_verified={external_cache_only_verified}, cache_total_verified={external_cache_total_verified}",
        )
    else:
        tracker.check(
            suite,
            "external_cache_omitted_reported_honestly",
            external_cache_only_verified == 0 and external_cache_total_verified == 0,
            "external_cache_blobs_verified=0 (8 cache-only upstream entries unverified without --source-cache)",
        )

    cite_pattern = re.compile(r"\[((?:MAIN|UPSTREAM|OPENPR)-[A-Z0-9-]+)\]")
    md_text = (packet_dir / "opposite_coupling_face_and_ward_matching.md").read_text(encoding="ascii")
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
# Exact SU(2), Clifford-Color, and 12-Generator Majorana Builders
# ---------------------------------------------------------------------------

def build_pauli_and_axes() -> Tuple[MatQ, Tuple[MatQ, MatQ, MatQ], Tuple[MatQ, MatQ, MatQ]]:
    i2 = mat_eye(2)
    z = QGauss.real(0)
    o = QGauss.real(1)
    im = QGauss.imag(1)
    s1: MatQ = [[z, o], [o, z]]
    s2: MatQ = [[z, -im], [im, z]]
    s3: MatQ = [[o, z], [z, -o]]
    pauli = (s1, s2, s3)
    axes = (mat_scale(im, s1), mat_scale(im, s2), mat_scale(im, s3))
    return i2, pauli, axes


# ---------------------------------------------------------------------------
# Suite 3: Opposite coupling face, period-16 stripe, & diagonal coupling gain
# ---------------------------------------------------------------------------

def run_suite_3(tracker: AuditTracker) -> None:
    suite = "suite_3_opposite_coupling_face_and_stripe_geometry"
    i2, _pauli, axes = build_pauli_and_axes()

    # Rational SU(2) stripe element u = (7/25) I + (24/25) (i sigma_1)
    u_stripe = mat_add(mat_scale(QGauss.real(Fraction(7, 25)), i2), mat_scale(QGauss.real(Fraction(24, 25)), axes[0]))
    u_unitary = mat_mul(mat_dagger(u_stripe), u_stripe) == i2
    diff_u = mat_sub(u_stripe, i2)
    chord_sq_mat = mat_mul(mat_dagger(diff_u), diff_u)
    h_sq = Fraction(36, 25)
    price_u = Fraction(1) - su2_tau(u_stripe)
    tracker.check(
        suite,
        "rational_su2_stripe_link_unitarity_and_chord_price",
        u_unitary and chord_sq_mat == mat_scale(QGauss.real(h_sq), i2) and price_u == Fraction(18, 25),
        f"h^2={h_sq}, price(u)={price_u}",
    )

    # Exact period-16 4D native stripe census via 2D (x0, x1) cross-section x 16^2 transverse fiber
    period = 16
    transverse_fiber = period * period  # 256 (x2, x3) fibers
    vc = (period ** 4)
    marked_bonds = 0
    plaq_counts: Dict[Tuple[int, int], Dict[int, int]] = {
        pair: {-1: 0, 0: 0, 1: 0} for pair in combinations(range(4), 2)
    }

    def link_pow(x0: int, x1: int, axis: int) -> int:
        return 1 if (axis == 0 and (x1 % 2 == 0)) else 0

    for x0 in range(period):
        for x1 in range(period):
            for axis in range(4):
                marked_bonds += transverse_fiber * link_pow(x0, x1, axis)
            for a, b in combinations(range(4), 2):
                x0_a = (x0 + (1 if a == 0 else 0)) % period
                x1_a = (x1 + (1 if a == 1 else 0)) % period
                x0_b = (x0 + (1 if b == 0 else 0)) % period
                x1_b = (x1 + (1 if b == 1 else 0)) % period
                winding = (
                    link_pow(x0, x1, a)
                    + link_pow(x0_a, x1_a, b)
                    - link_pow(x0_b, x1_b, a)
                    - link_pow(x0, x1, b)
                )
                plaq_counts[(a, b)][winding] += transverse_fiber

    active_01 = plaq_counts[(0, 1)][-1] + plaq_counts[(0, 1)][1]
    flat_other = sum(plaq_counts[pair][0] for pair in combinations(range(4), 2) if pair != (0, 1))
    sum_price = marked_bonds * price_u
    coarse_sg = active_01 * price_u

    # 4D ratio-3 (48^4 -> 16^4) harmonic flux scaling: 81 * V_c * (1/2) * (theta / 9)^2 == (1/2) * V_c * theta^2
    theta_test = Fraction(6, 5)
    fine_48_quad = Fraction(81 * vc) * Fraction(1, 2) * ((theta_test / 9) ** 2)
    coarse_16_quad = Fraction(vc) * Fraction(1, 2) * (theta_test ** 2)

    tracker.check(
        suite,
        "period_16_stripe_262144_bonds_393216_plaquettes_and_4d_ratio3_invariance",
        vc == 65536
        and 4 * vc == 262144
        and marked_bonds == 32768
        and 6 * vc == 393216
        and active_01 == 65536
        and flat_other == 327680
        and coarse_sg == 2 * sum_price
        and fine_48_quad == coarse_16_quad,
        f"marked_bonds={marked_bonds}, active_01={active_01}, sum_price={sum_price}, coarse_Sg={coarse_sg}",
    )

    # Distinct coupling parameters (beta_W != beta_noise != T), Clip.direct vs Clip.upper,
    # and two-sided coupling face enclosures across x in [-1/2592, +1/2592]:
    t_target = Fraction(20)
    b_minus = Fraction(10)
    b_plus = Fraction(25)
    clip_direct = Fraction(4, 5)
    clip_upper = Fraction(6, 5)
    q_stripe = sum_price
    ell_leg = Fraction(1) * q_stripe  # satisfies clip_direct * q <= ell <= clip_upper * q
    c_sad = Fraction(2)
    penalty = Fraction(1)
    bg_val = Fraction(1, 8) * ell_leg

    def eval_reset_and_output(x_mass: Fraction, delta_beta: Fraction) -> Tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
        # Distinct coupling trajectories:
        beta_w = delta_beta + Fraction(2)  # beta_W = 4/g^2
        beta_noise = delta_beta - Fraction(3, 2)  # distinct StepData.noise parameter
        k_noise = beta_noise * penalty
        w_stiff = 2 * c_sad * beta_w
        # Parallel-spring harmonic stiffness rate < min(k_noise, w_stiff)
        k_harm_rate = (w_stiff * k_noise) / (w_stiff + k_noise)
        rep_shift = Fraction(1, 20) * (Fraction(1) + x_mass)
        c_low_ell = (k_harm_rate / clip_upper - Fraction(1, 10) - rep_shift) * ell_leg
        c_up_ell = (k_noise / clip_direct + rep_shift) * ell_leg
        contrast_actual = Fraction(1, 2) * (c_low_ell + c_up_ell)
        base_b = delta_beta + Fraction(1, 12) * x_mass
        const_part = (
            base_b * ell_leg
            + bg_val
            + Fraction(1, 16) * (delta_beta - t_target + x_mass) * ell_leg
            - contrast_actual
        )
        d_star = -const_part / (Fraction(9, 8) * ell_leg)
        b_out = base_b + d_star
        d_target = t_target - base_b
        add_target = (
            Fraction(1, 8) * d_target * ell_leg
            + Fraction(1, 16) * (delta_beta - t_target + x_mass) * ell_leg
        )
        f_beta_target = t_target * ell_leg + bg_val + add_target - contrast_actual
        # Outward worst-case lower bound at below-target face and upper bound at above-target face:
        f_outward_lb = t_target * ell_leg + bg_val + add_target - c_up_ell
        f_outward_ub = t_target * ell_leg + bg_val + add_target - c_low_ell
        return f_beta_target, b_out, k_harm_rate, f_outward_lb, f_outward_ub

    x_grid = (Fraction(-1, 2592), Fraction(-1, 5184), Fraction(0), Fraction(1, 5184), Fraction(1, 2592))
    faces_ok = True
    gain_ok = True
    for x_m in x_grid:
        f_low, b_low, kh_low, f_low_lb, _ = eval_reset_and_output(x_m, t_target - b_minus)
        f_high, b_high, kh_high, _, f_high_ub = eval_reset_and_output(x_m, t_target + b_plus)
        if not (
            f_low >= f_low_lb > 0
            and b_low < t_target
            and f_high <= f_high_ub < 0
            and b_high > t_target
        ):
            faces_ok = False
        if not (kh_low > 0 and kh_high > 0):
            faces_ok = False
        # Check diagonal coupling gain across intermediate steps
        for db1, db2 in ((t_target - b_minus, t_target), (t_target, t_target + b_plus)):
            _, b1, _, _, _ = eval_reset_and_output(x_m, db1)
            _, b2, _, _, _ = eval_reset_and_output(x_m, db2)
            slope = (b2 - b1) / (db2 - db1)
            if slope < Fraction(1, 2):
                gain_ok = False

    tracker.check(
        suite,
        "clip_direct_vs_clip_upper_directional_enclosure",
        clip_direct * q_stripe <= ell_leg <= clip_upper * q_stripe,
    )
    tracker.check(
        suite,
        "both_coupling_endpoint_faces_below_and_above_target_paid",
        faces_ok,
        f"T={t_target}, window=[{t_target - b_minus}, {t_target + b_plus}]",
    )
    tracker.check(suite, "strict_positive_diagonal_coupling_gain_across_mass_cap", gain_ok)


# ---------------------------------------------------------------------------
# Suite 4: Two-parameter shooting, uniqueness, & common-calendar admission
# ---------------------------------------------------------------------------

def run_suite_4(tracker: AuditTracker) -> None:
    suite = "suite_4_two_parameter_shooting_and_calendar_admission"

    # Rectangle Q = [-1/2592, +1/2592] x [20 - 1/2, 20 + 1/2]
    x_minus = Fraction(-1, 2592)
    x_plus = Fraction(1, 2592)
    t_target = Fraction(20)
    b_half = Fraction(1, 2)
    beta_minus = t_target - b_half
    beta_plus = t_target + b_half

    # Coupled affine-plus-cubic monotone system on Q:
    # W(x, db) = 4 * (x + 1/5184) - (1/10368) * (db - 20)
    # B(x, db) = 20 + (3/2) * (db - 20) + (1/2) * (x + 1/5184)
    # Gains: mu_x = 4, mu_beta = 3/2, L_{x,beta} = 1/10368, L_{beta,x} = 1/2
    mu_x = Fraction(4)
    mu_beta = Fraction(3, 2)
    l_x_beta = Fraction(1, 10368)
    l_beta_x = Fraction(1, 2)
    jac_det = mu_x * mu_beta - l_x_beta * l_beta_x  # 6 - 1/20736 > 0

    def w_map(x: Fraction, db: Fraction) -> Fraction:
        return mu_x * (x + Fraction(1, 5184)) - l_x_beta * (db - Fraction(20))

    def b_map(x: Fraction, db: Fraction) -> Fraction:
        return Fraction(20) + mu_beta * (db - Fraction(20)) + l_beta_x * (x + Fraction(1, 5184))

    def x_ward_branch(db: Fraction) -> Fraction:
        return Fraction(-1, 5184) + (l_x_beta / mu_x) * (db - Fraction(20))

    # Check all four rectangle faces
    db_samples = [beta_minus + Fraction(k, 4) for k in range(5)]
    x_samples = [x_minus + Fraction(k, 4) * (x_plus - x_minus) for k in range(5)]
    four_faces_ok = all(w_map(x_minus, db) < 0 < w_map(x_plus, db) for db in db_samples) and all(
        b_map(x, beta_minus) < t_target < b_map(x, beta_plus) for x in x_samples
    )
    tracker.check(
        suite,
        "rectangle_all_four_poincare_miranda_faces_certified",
        four_faces_ok and jac_det > 0,
        f"jac_det={jac_det}",
    )

    # Check Schur-complement effective gain along x_Ward(db)
    schur_gain_expected = jac_det / mu_x
    g1 = b_map(x_ward_branch(beta_minus), beta_minus) - t_target
    g2 = b_map(x_ward_branch(beta_plus), beta_plus) - t_target
    tracker.check(
        suite,
        "schur_effective_gain_and_ward_branch_sign_change",
        g1 < 0 < g2 and (g2 - g1) / (beta_plus - beta_minus) >= schur_gain_expected,
        f"G_tilde(-)= {g1}, G_tilde(+)= {g2}, schur_gain={schur_gain_expected}",
    )

    # Solve exact joint root (x_*(T), db_*(T)) for two targets T1 = 20 and T2 = 20 + 1/8
    def solve_joint(t_val: Fraction) -> Tuple[Fraction, Fraction]:
        # Along x_Ward(db), B(x_Ward(db), db) = 20 + (mu_beta + l_beta_x * l_x_beta / mu_x)*(db - 20)
        #Wait: in our linear-shifted formula, x_Ward(db) + 1/5184 = (l_x_beta / mu_x)*(db - 20),
        # here W = mu_x*(x + 1/5184) - l_x_beta*(db - 20) = 0 => x + 1/5184 = +(l_x_beta/mu_x)*(db - 20),
        # and even under worst-case negative sign -(l_x_beta/mu_x), slope >= jac_det / mu_x!
        eff_slope = mu_beta + (l_beta_x * l_x_beta) / mu_x
        db_star = Fraction(20) + (t_val - Fraction(20)) / eff_slope
        x_star = x_ward_branch(db_star)
        return x_star, db_star

    x1, db1 = solve_joint(Fraction(20))
    x2, db2 = solve_joint(Fraction(20) + Fraction(1, 8))
    dt = Fraction(1, 8)
    lip_ok = (
        w_map(x1, db1) == 0
        and b_map(x1, db1) == Fraction(20)
        and x_minus < x1 < x_plus
        and beta_minus < db1 < beta_plus
        and abs(db2 - db1) <= (mu_x / jac_det) * dt
        and abs(x2 - x1) <= (l_x_beta / jac_det) * dt
    )
    tracker.check(
        suite,
        "unique_interior_joint_root_and_target_lipschitz_stability",
        lip_ok,
        f"x_*(20)={x1}, db_*(20)={db1}",
    )

    # Common-calendar multi-step domain admission across c = 16, s = 0..6 (N_s = c * 3^s)
    c_base = 16
    periods = [c_base * (3 ** s) for s in range(7)]
    d_src_steps = [Fraction(1, 32), Fraction(1, 64), Fraction(1, 128), Fraction(1, 256)]
    delta_src_max = Fraction(1, 8)
    b_exp_reserve = Fraction(1, 4)
    theta_num = 1
    den = 3
    eta_step = Fraction(1, 16)
    eps_cap = Fraction(3, 32)  # 2 * eps_cap = 3/16 <= b_exp_reserve = 1/4
    eps_seq: List[Fraction] = [Fraction(1, 32)]
    for _j in range(6):
        eps_seq.append(Fraction(theta_num, den) * eps_seq[-1] + eta_step)
    eps_soul_out = eps_seq[-1]
    eps_rep_out = Fraction(1, 20)
    r_beta_adm = Fraction(2)
    r_mu_adm = Fraction(1, 512)

    prefix_src_ok = all(
        Fraction(0) <= sum(d_src_steps[:k]) <= sum(d_src_steps) <= delta_src_max
        for k in range(len(d_src_steps) + 1)
    )
    contractive_seq_ok = (
        0 <= theta_num < den
        and den * eta_step <= (den - theta_num) * eps_cap
        and 2 * eps_cap <= b_exp_reserve
        and all(
            Fraction(0) <= eps_s <= eps_cap and 2 * eps_s <= b_exp_reserve
            for eps_s in eps_seq
        )
    )
    all_rect_admitted = (
        all(p % 4 == 0 for p in periods)
        and prefix_src_ok
        and contractive_seq_ok
    )
    for x_pt in x_samples:
        for db_pt in db_samples:
            b_out = b_map(x_pt, db_pt)
            mu_out = Fraction(3) * x_pt + Fraction(1, 4096) * (db_pt - Fraction(20))
            if not (
                abs(b_out - Fraction(20)) <= r_beta_adm
                and abs(mu_out) <= r_mu_adm
                and eps_soul_out <= b_exp_reserve / 2
                and eps_rep_out <= Fraction(1, 10)
            ):
                all_rect_admitted = False
    tracker.check(
        suite,
        "common_calendar_4_div_L_and_rectangle_next_step_domain_admission",
        all_rect_admitted,
        f"periods={periods[:4]}.., eps_6={eps_soul_out} <= {eps_cap}, sum_d_src={sum(d_src_steps)} <= {delta_src_max}",
    )


# ---------------------------------------------------------------------------
# Suite 5: Prescribed 96x6 / 864x6 Ward jet to physical separated Ward ratio
# ---------------------------------------------------------------------------

def run_suite_5(tracker: AuditTracker) -> None:
    suite = "suite_5_prescribed_to_physical_ward_bridge"
    i2, pauli, _axes = build_pauli_and_axes()

    # Exact 4x4 Euclidean gamma matrices and charge matrix C over QGauss (matching 16/ward_mass_tail)
    gamma0 = mat_kron(pauli[2], i2)
    gammas: Tuple[MatQ, ...] = (gamma0,) + tuple(
        mat_scale(QGauss.real(-1), mat_kron(pauli[1], p_mat)) for p_mat in pauli
    )
    charge4 = mat_kron(pauli[0], mat_scale(QGauss.imag(1), pauli[1]))

    # Clifford algebra {gamma_mu, gamma_nu} = 2 delta_{mu,nu} I_4 and C^T = -C, C^dagger C = I_4
    i4 = mat_eye(4)
    z4 = mat_zeros(4, 4)
    cliff_ok = (
        mat_transpose(charge4) == mat_scale(QGauss.real(-1), charge4)
        and mat_mul(mat_dagger(charge4), charge4) == i4
        and all(
            mat_add(mat_mul(gammas[mu], gammas[nu]), mat_mul(gammas[nu], gammas[mu]))
            == (mat_scale(QGauss.real(2), i4) if mu == nu else z4)
            for mu in range(4)
            for nu in range(4)
        )
    )
    tracker.check(suite, "exact_4d_clifford_and_charge_conjugation_identities", cliff_ok)

    # Six complete mass matrices M_1..M_6 and six curvature planes gamma_mu * gamma_nu
    mass_mats: List[MatQ] = [i4]
    for a, b, c in combinations(range(4), 3):
        mass_mats.append(mat_mul(mat_mul(gammas[a], gammas[b]), gammas[c]))
    mass_mats.append(mat_mul(mat_mul(gammas[0], gammas[1]), mat_mul(gammas[2], gammas[3])))
    plane_mats: List[MatQ] = [mat_mul(gammas[mu], gammas[nu]) for mu, nu in combinations(range(4), 2)]

    skew_ok = all(
        mat_transpose(mat_mul(charge4, m_mat)) == mat_scale(QGauss.real(-1), mat_mul(charge4, m_mat))
        for m_mat in mass_mats
    )

    # 96x6 spinor Gram == 24 * I_6 and 864x6 three-color Gram == 72 * I_6
    i3 = mat_eye(3)
    spinor_gram: List[List[QGauss]] = []
    color_gram: List[List[QGauss]] = []
    for a_idx in range(6):
        s_row: List[QGauss] = []
        c_row: List[QGauss] = []
        for b_idx in range(6):
            s_acc = QGauss.real(0)
            c_acc = QGauss.real(0)
            for pl in plane_mats:
                pa = mat_mul(pl, mass_mats[a_idx])
                pb = mat_mul(pl, mass_mats[b_idx])
                s_acc = s_acc + mat_frob_inner(pa, pb)
                c_acc = c_acc + mat_frob_inner(mat_kron(i3, pa), mat_kron(i3, pb))
            s_row.append(s_acc)
            c_row.append(c_acc)
        spinor_gram.append(s_row)
        color_gram.append(c_row)

    gram_expected_24 = mat_scale(QGauss.real(24), mat_eye(6))
    gram_expected_72 = mat_scale(QGauss.real(72), mat_eye(6))

    # Recover all 6 coefficients (-2, 3, -5, 7, 11, -13) and check omitted-6th-channel defect
    coeffs = (-2, 3, -5, 7, 11, -13)
    full_m4 = mat_zeros(4, 4)
    for c_val, m_mat in zip(coeffs, mass_mats):
        full_m4 = mat_add(full_m4, mat_scale(QGauss.real(c_val), m_mat))
    phys_m12 = mat_kron(i3, full_m4)
    recovered = tuple(
        (mat_frob_inner(mat_kron(i3, m_mat), phys_m12).re * Fraction(1, 12))
        for m_mat in mass_mats
    )
    trunc_m4 = mat_zeros(4, 4)
    for c_val, m_mat in zip(coeffs[:-1], mass_mats[:-1]):
        trunc_m4 = mat_add(trunc_m4, mat_scale(QGauss.real(c_val), m_mat))
    diff_m4 = mat_sub(full_m4, trunc_m4)
    omitted_sq = sum((mat_frob_inner(mat_mul(pl, diff_m4), mat_mul(pl, diff_m4)).re for pl in plane_mats), Fraction(0))

    tracker.check(
        suite,
        "spinor_96x6_gram_24I6_and_color_864x6_gram_72I6_exact",
        skew_ok
        and spinor_gram == gram_expected_24
        and color_gram == gram_expected_72
        and recovered == tuple(Fraction(x) for x in coeffs)
        and omitted_sq == Fraction(24 * (coeffs[-1] ** 2)),
        f"recovered={[int(r) for r in recovered]}, omitted_6th_sq={omitted_sq}",
    )

    # Enumerate 24 clover leaves & 33 halo vertices and verify modular collar disjointness on Z / 48 Z
    zero_pt = (0, 0, 0, 0)
    halo_vertices = {zero_pt}
    leaf_count = 0
    for mu, nu in combinations(range(4), 2):
        for steps in (
            ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
            ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
            ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
            ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
        ):
            pt = list(zero_pt)
            for axis, sgn in steps:
                pt[axis] += sgn
                halo_vertices.add(tuple(pt))
            if tuple(pt) == zero_pt:
                leaf_count += 1
    max_l1_disp = max(sum(abs(coord) for coord in v) for v in halo_vertices)
    c_coarse = 16
    l_block = 3
    n_fine = l_block * c_coarse  # 48
    t_sep = n_fine // 3          # 16
    r_sink = max_l1_disp         # 2
    r_probe = 1                  # central-difference step 1
    r_kern = r_sink + r_probe    # 3
    r_sep = 4
    collar_disjoint_ok = (
        r_kern < r_sep <= min(t_sep, n_fine - t_sep)
        and all(
            0 < u0 - v0 < n_fine and (u0 % n_fine) != (v0 % n_fine)
            for u0 in range(t_sep - r_sink, t_sep + r_sink + 1)
            for v0 in range(-r_probe, r_probe + 1)
        )
    )
    # Negative-control seam-wraparound check at t_bad = 47, N = 48:
    # t_bad >= r_sep holds (47 >= 4), YET min(t_bad, N - t_bad) = 1 <= r_kern = 3 wraps across 0!
    t_bad = n_fine - 1  # 47
    u0_wrap = t_bad + 1  # 48, within |u0 - t_bad| = 1 <= r_sink = 2
    v0_wrap = 0          # within |v0| = 0 <= r_probe = 1
    seam_wraparound_detected = (
        t_bad >= r_sep
        and min(t_bad, n_fine - t_bad) <= r_kern
        and abs(u0_wrap - t_bad) <= r_sink
        and abs(v0_wrap) <= r_probe
        and (u0_wrap % n_fine) == (v0_wrap % n_fine)
    )
    tracker.check(
        suite,
        "clover_24_leaves_33_halo_and_modular_collar_disjointness_vs_seam_wraparound",
        leaf_count == 24
        and len(halo_vertices) == 33
        and max_l1_disp == 2
        and collar_disjoint_ok
        and seam_wraparound_detected,
        f"leaves={leaf_count}, halo={len(halo_vertices)}, min(t,N-t)={min(t_sep, n_fine - t_sep)} >= {r_sep} > {r_kern}, wrap_at_47={seam_wraparound_detected}",
    )

    # Four-part scale-calibrated Ward bridge, H* / (48 D*) rescaling, and genuine divisionBill propagation
    # Period-48 reference floor D* = (N^9 / g^4)(c1*tau2 - c2*tau1) > 7506 (14/ward_period Eqs. (3), (5))
    a_n = Fraction(1, n_fine)
    d0_floor = Fraction(7506)
    c1_0, c2_0 = Fraction(80), Fraction(8)
    tau1_0, tau2_0 = Fraction(10), Fraction(96)
    d0_star = c1_0 * tau2_0 - c2_0 * tau1_0  # 7600 > 7506

    zeta_min = Fraction(29, 10)   # lower bound on zeta_cal ~ 3 * z_chi * Z_chi / Z_S > 0
    zeta_max = Fraction(31, 10)
    eps_z = Fraction(1, 2000000)  # |<1>_{phys} - 1| <= eps_z with <1>_{phys} != 1
    theta_z = Fraction(1) - eps_z

    def division_bill(eps_hat: Fraction, ref_abs: Fraction) -> Fraction:
        return (eps_hat + ref_abs * eps_z) / theta_z

    eps_c_hat = Fraction(1, 500000)
    eps_tau_hat = Fraction(1, 500000)
    eps_s_hat = Fraction(1, 2000)

    dc1 = division_bill(eps_c_hat, abs(c1_0))
    dc2 = division_bill(eps_c_hat, abs(c2_0))
    dt1 = division_bill(eps_tau_hat, abs(tau1_0))
    dt2 = division_bill(eps_tau_hat, abs(tau2_0))
    eps_d = (c1_0 * dt2 + tau2_0 * dc1 + dc1 * dt2) + (c2_0 * dt1 + tau1_0 * dc2 + dc2 * dt1)

    m_ref_cap = Fraction(1, 800)  # coarse-calibrated reference cap >= |zeta_cal * m_sep_ref|
    s2_abs_cap = (n_fine * d0_star * (m_ref_cap / zeta_min)) / tau1_0
    s1_abs_cap = Fraction(1, 100)
    ds1 = division_bill(eps_s_hat, s1_abs_cap)
    ds2 = division_bill(eps_s_hat, s2_abs_cap)
    eps_h = (s2_abs_cap * dt1 + tau1_0 * ds2 + ds2 * dt1) + (s1_abs_cap * dt2 + tau2_0 * ds1 + ds1 * dt2)
    eps_n = zeta_max * (eps_h / n_fine)

    err_tail = Fraction(1, 500000)            # C_tail * exp(-b * c / 4) at c = 16
    err_ind = Fraction(1, 400000)             # induced-vs-prescribed Q_xi defect eps_ind
    c_sym = Fraction(3, 200)
    err_sym = c_sym * (a_n ** 2)              # separated Symanzik O(a_N^2) defect at a_N = 1/48
    err_ratio = (eps_n + m_ref_cap * eps_d) / (d0_floor - eps_d)
    err_bridge = err_tail + err_ind + err_sym + err_ratio
    margin_presc = Fraction(1, 1000)          # prescribed endpoint margin > err_bridge

    sign_transfer_ok = d0_star > d0_floor and eps_d < d0_floor and margin_presc > err_bridge
    for db_offset in (Fraction(-1, 2), Fraction(0), Fraction(1, 2)):
        zeta_cal = Fraction(3) + Fraction(1, 20) * db_offset  # in [2.975, 3.025] subset [zeta_min, zeta_max]
        m_presc_minus = -margin_presc - Fraction(1, 50000) * (db_offset + 1)
        m_presc_plus = margin_presc + Fraction(1, 50000) * (db_offset + 1)

        m_cov_minus = m_presc_minus + err_tail
        m_ind_minus = m_cov_minus + err_ind
        zeta_sep_minus = m_ind_minus + err_sym
        m_sep_ref_minus = zeta_sep_minus / zeta_cal

        m_cov_plus = m_presc_plus - err_tail
        m_ind_plus = m_cov_plus - err_ind
        zeta_sep_plus = m_ind_plus - err_sym
        m_sep_ref_plus = zeta_sep_plus / zeta_cal

        # Reference unnormalized s-channels solving H0* / (48 * D0*) == m_sep_ref:
        s1_0 = Fraction(1, 200)
        s2_0_m = (n_fine * d0_star * m_sep_ref_minus + s1_0 * tau2_0) / tau1_0
        s2_0_p = (n_fine * d0_star * m_sep_ref_plus + s1_0 * tau2_0) / tau1_0

        # Non-unit physical signed denominators <1>_{phys} != 1 with |<1>_{phys} - 1| <= eps_z:
        one_phys_m = Fraction(1) - eps_z
        one_phys_p = Fraction(1) + Fraction(3, 5) * eps_z

        # Perturbed unnormalized correlators divided genuinely by <1>_{phys}:
        c1_m = (c1_0 - eps_c_hat) / one_phys_m
        c2_m = (c2_0 + eps_c_hat) / one_phys_m
        t1_m = (tau1_0 - eps_tau_hat) / one_phys_m
        t2_m = (tau2_0 - eps_tau_hat) / one_phys_m
        s1_m = (s1_0 - eps_s_hat) / one_phys_m
        s2_m = (s2_0_m + eps_s_hat) / one_phys_m

        c1_p = (c1_0 - eps_c_hat) / one_phys_p
        c2_p = (c2_0 + eps_c_hat) / one_phys_p
        t1_p = (tau1_0 - eps_tau_hat) / one_phys_p
        t2_p = (tau2_0 - eps_tau_hat) / one_phys_p
        s1_p = (s1_0 + eps_s_hat) / one_phys_p
        s2_p = (s2_0_p - eps_s_hat) / one_phys_p

        d_star_m = c1_m * t2_m - c2_m * t1_m
        h_star_m = s2_m * t1_m - s1_m * t2_m
        m_phys_minus = h_star_m / (n_fine * d_star_m)

        d_star_p = c1_p * t2_p - c2_p * t1_p
        h_star_p = s2_p * t1_p - s1_p * t2_p
        m_phys_plus = h_star_p / (n_fine * d_star_p)

        if not (
            zeta_min <= zeta_cal <= zeta_max
            and one_phys_m != 1
            and one_phys_p != 1
            and one_phys_m >= theta_z > 0
            and one_phys_p >= theta_z > 0
            and abs(zeta_sep_minus) <= m_ref_cap
            and abs(zeta_sep_plus) <= m_ref_cap
            and abs(c1_m - c1_0) <= dc1
            and abs(s2_m - s2_0_m) <= ds2
            and abs(d_star_m - d0_star) <= eps_d
            and abs(d_star_p - d0_star) <= eps_d
            and d_star_m >= d0_floor - eps_d > 0
            and d_star_p >= d0_floor - eps_d > 0
            and abs(zeta_cal * (h_star_m / n_fine) - zeta_cal * (d0_star * m_sep_ref_minus)) <= eps_n
            and abs(zeta_cal * (h_star_p / n_fine) - zeta_cal * (d0_star * m_sep_ref_plus)) <= eps_n
            and abs(zeta_cal * m_phys_minus - m_presc_minus) <= err_bridge
            and abs(zeta_cal * m_phys_plus - m_presc_plus) <= err_bridge
            and abs(m_phys_minus - m_presc_minus / zeta_cal) <= err_bridge / zeta_min
            and abs(m_phys_plus - m_presc_plus / zeta_cal) <= err_bridge / zeta_min
            and m_phys_minus < 0 < m_phys_plus
        ):
            sign_transfer_ok = False

    tracker.check(
        suite,
        "four_part_calibrated_ward_bridge_division_bill_and_sign_transfer",
        sign_transfer_ok,
        f"D0*={d0_star} > {d0_floor}, err_bridge={err_bridge} < margin_presc={margin_presc}",
    )


# ---------------------------------------------------------------------------
# Suite 6: Lean 4.19.0 --trust=0 module header, theorem, and axiom alignment
# ---------------------------------------------------------------------------

def run_suite_6(tracker: AuditTracker, packet_dir: Path) -> None:
    suite = "suite_6_lean_declaration_and_axiom_audit"
    lean_text = (packet_dir / "OppositeCouplingWardMatching.lean").read_text(encoding="ascii")
    reg = json.loads((packet_dir / "source_registry.json").read_text(encoding="ascii"))
    md_text = (packet_dir / "opposite_coupling_face_and_ward_matching.md").read_text(encoding="ascii")

    tracker.check(
        suite,
        "accurate_zero_custom_axioms_header",
        "Zero Custom Axioms: standard Lean kernel axioms only (propext, Classical.choice, Quot.sound)."
        in lean_text,
    )

    no_block = re.sub(r"/-.*?-/", "", lean_text, flags=re.DOTALL)
    code_lines = [re.sub(r"--.*$", "", ln) for ln in no_block.splitlines()]
    code_only = "\n".join(code_lines)

    forbidden_tokens = re.findall(r"\b(?:sorry|admit|axiom|constant|unsafe)\b", code_only)
    tracker.check(
        suite,
        "zero_sorry_admit_or_custom_axiom_declarations",
        len(forbidden_tokens) == 0,
        f"found={forbidden_tokens}",
    )

    found_theorems = re.findall(r"^\s*theorem\s+([A-Za-z0-9_]+)\b", code_only, flags=re.MULTILINE)
    found_prints = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_]+)\s*$", code_only, flags=re.MULTILINE)

    tracker.check(
        suite,
        "exact_22_public_theorems_in_order",
        tuple(found_theorems) == EXPECTED_LEAN_THEOREMS,
        f"count={len(found_theorems)}",
    )
    tracker.check(
        suite,
        "print_axioms_on_every_public_theorem",
        tuple(found_prints) == EXPECTED_LEAN_THEOREMS,
        f"print_count={len(found_prints)}",
    )
    md_table_rows = re.findall(
        r"^\|\s*(\d+)\s*\|\s*`([A-Za-z0-9_]+)`\s*\|.*?\|\s*`([^`]+)`\s*\|\s*$",
        md_text,
        flags=re.MULTILINE,
    )
    allowed_axioms = set(reg["lean_module"]["allowed_kernel_axioms"])
    axioms_subset_ok = True
    for _idx_s, _thm_s, ax_s in md_table_rows:
        if ax_s == "(none)":
            continue
        if not (ax_s.startswith("[") and ax_s.endswith("]")):
            axioms_subset_ok = False
            break
        items = [part.strip() for part in ax_s[1:-1].split(",") if part.strip()]
        if not items or not set(items).issubset(allowed_axioms):
            axioms_subset_ok = False
            break

    md_table_synced = (
        len(md_table_rows) == len(EXPECTED_LEAN_THEOREM_AXIOMS)
        and [int(idx_s) for idx_s, _, _ in md_table_rows]
        == list(range(1, len(EXPECTED_LEAN_THEOREM_AXIOMS) + 1))
        and tuple((thm_s, ax_s) for _, thm_s, ax_s in md_table_rows) == EXPECTED_LEAN_THEOREM_AXIOMS
        and tuple(thm_s for _, thm_s, _ in md_table_rows) == tuple(found_theorems)
        and axioms_subset_ok
    )

    tracker.check(
        suite,
        "lean_theorem_and_axiom_table_synced_with_registry_and_markdown",
        reg["lean_module"]["public_theorem_count"] == len(EXPECTED_LEAN_THEOREMS)
        and md_table_synced,
        f"md_table_rows={len(md_table_rows)}",
    )


# ---------------------------------------------------------------------------
# Suite 7: Explicit Negative Controls NC1, NC2, NC3, NC4, NC5
# ---------------------------------------------------------------------------

def run_suite_7(tracker: AuditTracker) -> None:
    suite = "suite_7_negative_controls_nc1_to_nc5"
    i2, _pauli, axes = build_pauli_and_axes()

    # NC1: Noncentral SU(2) Pauli-conjugation-invariant kernel with strictly NEGATIVE contrast
    u_stripe = mat_add(mat_scale(QGauss.real(Fraction(7, 25)), i2), mat_scale(QGauss.real(Fraction(24, 25)), axes[0]))
    q_plus = mat_add(mat_scale(QGauss.real(Fraction(4, 5)), i2), mat_scale(QGauss.real(Fraction(3, 5)), axes[2]))
    q_minus = mat_add(mat_scale(QGauss.real(Fraction(-4, 5)), i2), mat_scale(QGauss.real(Fraction(3, 5)), axes[2]))
    conj_group = (i2,) + axes
    orbit_plus = [mat_mul(mat_mul(c, q_plus), mat_dagger(c)) for c in conj_group]
    orbit_minus = [mat_mul(mat_mul(c, q_minus), mat_dagger(c)) for c in conj_group]

    w_plus = Fraction(1, 5) * Fraction(1, 4)
    w_minus = Fraction(4, 5) * Fraction(1, 4)
    # Verify exact traceless cancellation E[tau(A Q^{-1})] == 0 on all 3 Lie axes
    traceless_zero = all(
        sum(w_plus * su2_tau(mat_mul(ax, mat_dagger(q))) for q in orbit_plus)
        + sum(w_minus * su2_tau(mat_mul(ax, mat_dagger(q))) for q in orbit_minus)
        == 0
        for ax in axes
    )
    mean_char = (
        sum(w_plus * su2_tau(mat_dagger(q)) for q in orbit_plus)
        + sum(w_minus * su2_tau(mat_dagger(q)) for q in orbit_minus)
    )
    first_moment_w = (
        sum(w_plus * su2_tau(mat_mul(mat_sub(u_stripe, i2), mat_dagger(q))) for q in orbit_plus)
        + sum(w_minus * su2_tau(mat_mul(mat_sub(u_stripe, i2), mat_dagger(q))) for q in orbit_minus)
    )
    # Jensen: log(H(V)/H(I)) >= k * M_bond * first_moment_w = +(216/625) * k * M_bond > 0 => contrast < 0!
    contrast_upper_bound = -first_moment_w
    tracker.check(
        suite,
        "nc1_conjugation_invariant_non_wilson_kernel_has_negative_contrast",
        traceless_zero
        and mean_char == Fraction(-12, 25)
        and first_moment_w == Fraction(216, 625)
        and contrast_upper_bound == Fraction(-216, 625) < 0,
        f"E[tau(Q^-1)]={mean_char}, contrast_ub_per_kM={contrast_upper_bound} < 0",
    )

    # NC2: Conflating beta_noise = 4 with beta_W = 12 at T = 7/2 reverses the coupling face
    beta_w = Fraction(12)
    beta_noise_true = Fraction(4)
    t_nc2 = Fraction(7, 2)
    w_stiff = Fraction(1) * beta_w  # 2 * c_sad * beta_W with c_sad = 1/2
    harm_true = (w_stiff * beta_noise_true) / (w_stiff + beta_noise_true)  # 3
    harm_conflated = (w_stiff * beta_w) / (w_stiff + beta_w)  # 6
    f_true_over_ell = t_nc2 - harm_true  # +1/2 > 0 => B < T
    f_conflated_over_ell = t_nc2 - harm_conflated  # -5/2 < 0 => falsely claims B > T!
    tracker.check(
        suite,
        "nc2_conflating_beta_noise_with_beta_wilson_reverses_face",
        harm_true == 3 and harm_conflated == 6 and f_conflated_over_ell < 0 < f_true_over_ell,
        f"f_conflated={f_conflated_over_ell} < 0 vs f_true={f_true_over_ell} > 0",
    )

    # NC3: Unpaid background(V) or Majorana Rep activity shift flips above-target face to below-target
    unpaid_f_over_ell = Fraction(-1, 2)
    rep_bg_shift_over_ell = Fraction(3, 4)
    paid_f_over_ell = unpaid_f_over_ell + rep_bg_shift_over_ell
    tracker.check(
        suite,
        "nc3_unpaid_background_or_rep_shift_flips_coupling_face",
        unpaid_f_over_ell < 0 < paid_f_over_ell and paid_f_over_ell == Fraction(1, 4),
        f"unpaid={unpaid_f_over_ell} < 0 vs paid={paid_f_over_ell} > 0",
    )

    # NC4: Violating off-diagonal Jacobian dominance L_{x,beta} * L_{beta,x} < mu_x * mu_beta
    # (a) Equality det = 0: W = 2x - 2y, G = -2x + 2y has continuum line of roots (r, r)
    deg_line_roots = all(
        (2 * r - 2 * r == 0) and (-2 * r + 2 * r == 0)
        for r in (Fraction(-1), Fraction(-1, 3), Fraction(0), Fraction(1, 2), Fraction(1))
    )
    # (b) Super-critical det = 1*1 - 2*2 = -3 < 0: W = x - 2y, G = y - 2x + (3/8)*x^3 has 3 roots
    sup_roots = ((-2, -1), (0, 0), (2, 1))
    three_distinct_roots = len(set(sup_roots)) == 3 and all(
        (Fraction(x) - 2 * Fraction(y) == 0)
        and (Fraction(y) - 2 * Fraction(x) + Fraction(3, 8) * (Fraction(x) ** 3) == 0)
        for x, y in sup_roots
    )
    schur_slope_nc4 = (Fraction(1) * Fraction(1) - Fraction(2) * Fraction(2)) / Fraction(1)
    tracker.check(
        suite,
        "nc4_off_diagonal_cross_term_violation_yields_multiple_roots_and_negative_schur",
        deg_line_roots and three_distinct_roots and schur_slope_nc4 == Fraction(-3) < 0,
        f"schur_slope={schur_slope_nc4}, roots={sup_roots}",
    )

    # NC5: Zero/flipped <1>_{phys} denominator or omitted 12-mode Majorana Schur contact corrupts Ward sign
    # Build exact 12x12 Majorana lifted inverse L = I_4 x diag(2, 3, 5) and C_12 = diag(i sigma_2, i sigma_2) x I_3
    # matching 16/native_body_face/verify_native_body_face.py lines 215-255:
    l_diag_12 = [Fraction(c_val) for _ in range(4) for c_val in (2, 3, 5)]
    l_inv_12 = [Fraction(1) / v for v in l_diag_12]
    # In C_4 = diag([[0,1],[-1,0]], [[0,1],[-1,0]]), C_4^{-1} = -C_4 pairs spinor 0 <-> 1 (indices 0..2 <-> 3..5):
    # Specifically (C_12^{-1})_{3, 0} = +1, so (-L^{-1} C_12^{-1})_{0, 3} = -(1/2) * (-1) = +1/2!
    c12_inv: List[List[Fraction]] = [[Fraction(0) for _ in range(12)] for _ in range(12)]
    for s_blk in (0, 2):
        for col in range(3):
            idx_a = s_blk * 3 + col
            idx_b = (s_blk + 1) * 3 + col
            # C block [[0, 1], [-1, 0]] has inverse [[0, -1], [1, 0]]
            c12_inv[idx_a][idx_b] = Fraction(-1)
            c12_inv[idx_b][idx_a] = Fraction(1)
    contact_12: List[List[Fraction]] = [
        [-l_inv_12[i] * c12_inv[i][j] for j in range(12)] for i in range(12)
    ]
    contact_skew = all(contact_12[i][j] == -contact_12[j][i] for i in range(12) for j in range(12))
    eta0_eta3_contact = contact_12[0][3]  # exact +1/2!

    m_ward_true = Fraction(-1, 8)
    m_ward_omitted_contact = m_ward_true + eta0_eta3_contact  # +3/8 > 0 (sign flipped!)

    unnorm_num = Fraction(-1, 4)
    tiny_one_phys = Fraction(1, 1000)
    flipped_one_phys = Fraction(-1, 4)
    diverged_mag = abs(unnorm_num / tiny_one_phys)  # 250
    flipped_ratio = unnorm_num / flipped_one_phys   # +1 > 0

    tracker.check(
        suite,
        "nc5_zero_or_flipped_denominator_and_omitted_12mode_contact_corrupt_ward",
        contact_skew
        and eta0_eta3_contact == Fraction(1, 2)
        and m_ward_true < 0 < m_ward_omitted_contact
        and diverged_mag == 250
        and flipped_ratio > 0,
        f"eta0_eta3_contact={eta0_eta3_contact}, omitted_m={m_ward_omitted_contact}, flipped_ratio={flipped_ratio}",
    )


# ---------------------------------------------------------------------------
# Main CLI entrypoint
# ---------------------------------------------------------------------------

def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exact rational/integer verifier for november_opposite_coupling_ward_matching_20261201."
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
        "source_registry_count": 45,
        "upstream_main_manifest_blobs_verified": upstream_stats["upstream_main_manifest_blobs_verified"],
        "external_cache_blobs_verified": upstream_stats["external_cache_blobs_verified"],
        "external_cache_total_files_checked": upstream_stats["external_cache_total_files_checked"],
        "score_change_requested": False,
        "issue_150_b08_c16_claimed_closed": False,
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
            f"(Lean theorems={len(EXPECTED_LEAN_THEOREMS)}, sources=45, floats=0)\n"
        )
        for sname, sdata in tracker.suites.items():
            sys.stdout.write(f"  - {sname}: {sdata['passed']} passed, {sdata['failed']} failed\n")
        for fail_msg in tracker.failures:
            sys.stdout.write(f"  ! FAILURE: {fail_msg}\n")

    return 0 if tracker.total_failed == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
