#!/usr/bin/env python3
"""Render and validate the coordination layer; never assign scientific credit.

Run from any directory.  The repository is located relative to this file.
GitHub Issues hold live ownership and task state.  All inputs here are snapshots
or stable work-packet specifications, not a second live task tracker.
"""

import argparse
import copy
import datetime
import hashlib
import json
import re
import runpy
import sys
from fractions import Fraction
from pathlib import Path, PurePosixPath


ROOT = Path(__file__).resolve().parents[1]
SHA = re.compile(r"[0-9a-f]{40}\Z")
IDENTIFIER = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]*\Z")


class Invalid(ValueError):
    """A coordination input or generated document is invalid."""


def require(condition, message):
    if not condition:
        raise Invalid(message)


def string(value, where):
    require(isinstance(value, str) and bool(value.strip()), where + ": expected nonempty text")
    return value


def strings(value, where, nonempty=False):
    require(isinstance(value, list), where + ": expected a list")
    require(not nonempty or bool(value), where + ": cannot be empty")
    for index, item in enumerate(value):
        string(item, "{}[{}]".format(where, index))


def sha(value, where):
    require(isinstance(value, str) and SHA.fullmatch(value), where + ": expected a full lowercase commit/blob SHA")


def path(value, where):
    string(value, where)
    parsed = PurePosixPath(value)
    require(not parsed.is_absolute() and ".." not in parsed.parts
            and "\\" not in value and ":" not in value and value != ".",
            where + ": expected a safe repository-relative path")


def integer(value, where, minimum=1):
    require(type(value) is int and value >= minimum, where + ": expected an integer >= " + str(minimum))


def score_text(value):
    """Render a copied exact score without binary floating-point conversion."""
    require(type(value) is int or isinstance(value, Fraction),
            "score: expected an integer or an exact Fraction; floats and booleans are invalid")
    value = Fraction(value)
    denominator = value.denominator
    twos = fives = 0
    while denominator % 2 == 0:
        twos += 1
        denominator //= 2
    while denominator % 5 == 0:
        fives += 1
        denominator //= 5
    require(denominator == 1, "score: exact decimal representation does not terminate")
    places = max(twos, fives)
    scale = 10 ** places
    scaled = abs(value.numerator) * (scale // value.denominator)
    sign = "-" if value < 0 else ""
    if not places:
        return sign + str(scaled)
    whole, tail = divmod(scaled, scale)
    return sign + str(whole) + "." + str(tail).zfill(places).rstrip("0")


def score(value, where, total):
    score_text(value)
    require(0 <= value <= total, where + ": score outside the declared point budget")


def rational_score(value, where, total):
    fields(value, ("numerator", "denominator"), where)
    integer(value["numerator"], where + ".numerator", minimum=0)
    integer(value["denominator"], where + ".denominator")
    result = Fraction(value["numerator"], value["denominator"])
    score(result, where, total)
    return result


def fields(value, required, where):
    require(isinstance(value, dict), where + ": expected an object")
    missing = sorted(set(required) - set(value))
    require(not missing, where + ": missing fields " + ", ".join(missing))


def git_blob_sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def post_revision_deltas(assessment, route_ids, milestone_ids):
    """Validate copied, unchanged-map proof increments after the refinement."""
    totals = {route: Fraction(0) for route in route_ids}
    if "assessment_updates" not in assessment:
        return totals  # Legacy assessments use the original historical equality.
    revision = assessment["scoring_revision"]
    fields(revision, ("previous_route_scores_rational",), "post-revision anchor")
    anchor_fields = [name for name in ("accepted_proof_commit", "accepted_revision_commit") if name in revision]
    require(len(anchor_fields) == 1, "post-revision anchor: exactly one accepted anchor is required")
    anchor = revision[anchor_fields[0]]
    sha(anchor, "scoring_revision." + anchor_fields[0])
    updates = assessment["assessment_updates"]
    require(isinstance(updates, list), "assessment.assessment_updates: expected a list")
    seen_commits, seen_atoms = {anchor}, set()
    refined = assessment.get("refined_milestones", {})
    if assessment["map_version"] in {"1.4.0", "1.5.0", "1.6.0"}:
        expected_anchor = "accepted_proof_commit" if assessment["map_version"] == "1.5.0" else "accepted_revision_commit"
        require(anchor_fields == [expected_anchor],
                "map" + assessment["map_version"] + " requires its declared accepted anchor")
        baseline_atoms = revision.get("baseline_completed_route_atoms")
        strings(baseline_atoms, "scoring_revision.baseline_completed_route_atoms")
        require(len(baseline_atoms) == len(set(baseline_atoms)), "duplicate credited baseline atom")
        for atom in baseline_atoms:
            pieces = atom.split(":")
            require(len(pieces) == 2 and pieces[0] in route_ids
                    and re.fullmatch(r"[A-F][0-9]{2}(?:\.[1-9][0-9]*)*", pieces[1])
                    and pieces[1].split(".")[0] in milestone_ids,
                    "invalid credited baseline atom")
            if "." in pieces[1]:
                require(refined.get(pieces[1].split(".")[0], {}).get("atomic_part_route_statuses", {})
                        .get(pieces[1], {}).get(pieces[0]) == "complete",
                        "unknown or incomplete credited baseline atom")
        seen_atoms.update(baseline_atoms)
    if assessment["map_version"] == "1.5.0":
        accepted_atoms = revision.get("accepted_proof_route_atoms")
        strings(accepted_atoms, "scoring_revision.accepted_proof_route_atoms")
        require(len(accepted_atoms) == len(set(accepted_atoms)), "duplicate accepted proof atom")
        accepted_routes = set()
        for atom in accepted_atoms:
            pieces = atom.split(":")
            require(len(pieces) == 2 and pieces[0] in route_ids
                    and re.fullmatch(r"[A-F][0-9]{2}(?:\.[1-9][0-9]*)*", pieces[1]),
                    "invalid accepted proof atom")
            route, identifier = pieces
            require(identifier not in refined and identifier.split(".")[0] in milestone_ids,
                    "unknown accepted proof atom or non-atomic parent")
            if "." in identifier:
                require(refined.get(identifier.split(".")[0], {}).get("atomic_part_route_statuses", {})
                        .get(identifier, {}).get(route) == "complete", "incomplete accepted proof atom")
            require(atom not in seen_atoms, "accepted proof repeats a credited baseline atom")
            seen_atoms.add(atom)
            accepted_routes.add(route)
        require(accepted_routes == {route for route in route_ids if rational_score(
                    revision["new_mathematical_score_increment_rational"][route], "accepted proof increment", 100) > 0},
                "accepted proof atoms and increment routes disagree")
    for index, update in enumerate(updates):
        where = "assessment.assessment_updates[{}]".format(index)
        fields(update, ("commit", "previous_assessment", "change_type", "route_point_deltas_rational",
                        "accounting_only_point_deltas_rational", "completed_route_atoms"), where)
        for name in ("commit", "previous_assessment"):
            sha(update[name], where + "." + name)
        require(update["commit"] not in seen_commits, where + ": duplicate or already counted proof commit")
        require(update["commit"] != update["previous_assessment"], where + ": invalid previous assessment provenance")
        seen_commits.add(update["commit"])
        string(update["change_type"], where + ".change_type")
        exact = {}
        for name in ("route_point_deltas_rational", "accounting_only_point_deltas_rational"):
            require(isinstance(update[name], dict) and set(update[name]) == route_ids,
                    where + "." + name + ": routes disagree")
            exact[name] = {route: rational_score(update[name][route], where + "." + name + "." + route,
                                                 assessment["total_points"]) for route in route_ids}
        require(all(value == 0 for value in exact["accounting_only_point_deltas_rational"].values()),
                where + ": unchanged-map accounting increments must be zero")
        strings(update["completed_route_atoms"], where + ".completed_route_atoms")
        completed_routes = set()
        for atom in update["completed_route_atoms"]:
            pieces = atom.split(":")
            require(len(pieces) == 2 and pieces[0] in route_ids
                    and re.fullmatch(r"[A-F][0-9]{2}(?:\.[1-9][0-9]*)*", pieces[1]),
                    where + ": invalid route:atom identifier")
            route, identifier = pieces
            parent = identifier.split(".")[0]
            require(parent in milestone_ids and identifier not in refined,
                    where + ": unknown milestone or non-atomic parent")
            if "." in identifier:
                statuses = refined.get(parent, {}).get("atomic_part_route_statuses", {})
                require(statuses.get(identifier, {}).get(route) == "complete",
                        where + ": unknown or incomplete atomic gate")
            require(atom not in seen_atoms, where + ": duplicate completed atomic gate")
            seen_atoms.add(atom)
            completed_routes.add(route)
        require(completed_routes == {route for route in route_ids
                                     if exact["route_point_deltas_rational"][route] > 0},
                where + ": proof deltas and completed-atom routes disagree")
        if "previous_current_pr_evidence" in update:
            prior = update["previous_current_pr_evidence"]
            fields(prior, ("pull_request", "commit"), where + ".previous_current_pr_evidence")
            integer(prior["pull_request"], where + ".previous_current_pr_evidence.pull_request")
            sha(prior["commit"], where + ".previous_current_pr_evidence.commit")
            require(prior["commit"] != update["commit"], where + ": invalid previous pull-request provenance")
            if "state_at_assessment" in prior:
                require(prior["state_at_assessment"] in {"open", "closed", "merged"},
                        where + ": invalid previous pull-request state")
        for route in route_ids:
            totals[route] += exact["route_point_deltas_rational"][route]
    return totals


PLACEHOLDER_COMMIT = "0" * 40


def pending_pins(source):
    """Pins that can only be filled after the assessment bytes are committed.

    A placeholder is explicit: `pending_pins` names the fields, the commit is forty
    zeros and the pull request is 0. Fill them, delete `pending_pins`, then render.
    """
    if "pending_pins" not in source:
        return set()
    pending = source["pending_pins"]
    strings(pending, "milestone_source.pending_pins", nonempty=True)
    require(set(pending) <= {"commit", "pull_request"} and len(set(pending)) == len(pending),
            "milestone_source.pending_pins: only commit and pull_request may be pending")
    if "commit" in pending:
        require(source["commit"] == PLACEHOLDER_COMMIT, "milestone_source.commit: pending pin must be forty zeros")
    if "pull_request" in pending:
        require(source["pull_request"] == 0, "milestone_source.pull_request: pending pin must be 0")
    return set(pending)


def published_completions(record, seen):
    """Count only missing availability on already-complete migration leaves.

    Obtain weights, statuses, and original PR dependence independently from
    the frozen ledger. Do not accept supplied numerical deltas.
    """
    fields(record, ("commit", "reviews", "completed_atoms"), "main_publication")
    require(set(record) == {"commit", "reviews", "completed_atoms"}, "unexpected publication fields")
    commit = record["commit"]
    sha(commit, "main_publication.commit")
    require(commit == "4eef54d95c2534afee3efbff966a9bdc761a4da1",
            "unreviewed main publication revision")
    folder = "docs/maintenance/reviews/main_evidence_20261213/"
    reviews = [commit + ":" + folder + name + ".md"
               for name in ("wdep_review", "ovdep_review", "bytes_review")]
    require(record["reviews"] == reviews, "publication review provenance")
    raw = (ROOT / "n1/milestones/history/map_1_6_0/ledger.json").read_bytes()
    require(git_blob_sha(raw) == "218e7780453dd525c106a1fb6db2398674290517",
            "publication baseline ledger changed")
    original = json.loads(raw, parse_float=Fraction)
    sources = {source["id"]: source for source in original["evidence"]}

    def atoms(parent, weight):
        if "credit_parts" not in parent:
            yield parent, weight
        else:
            for child in parent["credit_parts"]:
                yield from atoms(child, Fraction(child["credit_units"], parent["credit_divisor"]))

    eligible = {route: [] for route in ("wilson_majorana", "adjoint_overlap")}
    totals = dict.fromkeys(eligible, Fraction(0))
    for row in original["milestones"]:
        for atom, weight in atoms(row, Fraction(row["weight"])):
            for route in eligible:
                state = atom["routes"][route]
                if state["status"] == "complete" and any(
                        sources[ref["source"]]["availability"] == "open_pull_request"
                        for ref in state["closure_evidence"]):
                    require((route, atom["id"]) not in seen, "publication overlaps a status change")
                    eligible[route].append(atom["id"])
                    totals[route] += weight
    require(record["completed_atoms"] == eligible, "incorrect set of republished completions")
    return totals


def validate_graded_assessment(assessment, route_ids):
    """Map 1.7.0 (graded_v1): route score = sum of weight x grade over atomic records."""
    require(assessment.get("scoring_rule") == "graded_v1", "map1.7.0 requires the graded_v1 scoring rule")
    revision = assessment["scoring_revision"]
    fields(revision, ("from_map_version", "to_map_version", "review_status", "review_basis",
                      "distinct_code_review", "accounting_change_reason", "completion_audit"), "graded scoring revision")
    require((revision["from_map_version"], revision["to_map_version"]) == ("1.6.0", "1.7.0"),
            "graded scoring revision: expected map1.6.0 -> 1.7.0")
    if revision["review_status"] == "accepted" and revision["review_basis"] == "owner_directive":
        fields(revision.get("owner_directive"), ("date", "text"), "scoring_revision.owner_directive")
        string(revision["owner_directive"]["text"], "scoring_revision.owner_directive.text")
    total = assessment["total_points"]
    # A later scientific reassessment does not change the historical migration totals.
    changes = {kind: {route: Fraction(0) for route in route_ids} for kind in ("", "main_only_")}
    seen = set()
    # Only a recorded completion can contribute grade one here. Whole-weight
    # history is checked independently by post_revision_deltas.
    history = assessment.get("assessment_updates", [])
    require(isinstance(history, list), "assessment_updates: expected a list")
    finished = set()
    for row in history:
        fields(row, ("commit", "completed_route_atoms"), "graded completion record")
        sha(row["commit"], "graded completion record.commit")
        strings(row["completed_route_atoms"], "graded completion record.completed_route_atoms")
        finished.update((key, row["commit"]) for key in row["completed_route_atoms"])
    for item in assessment.get("graded_status_reassessments", []):
        fields(item, ("route", "atom", "weight", "previous_status", "status", "previous_grade", "grade",
                      "previous_main_only", "main_only", "scope_review"), "graded_status_reassessments")
        route, atom = item["route"], item["atom"]
        require(route in route_ids and isinstance(atom, str) and re.fullmatch(r"[A-F][0-9]{2}(?:\.[1-9][0-9]*)*", atom)
                and (route, atom) not in seen, "duplicate or invalid reassessed route atom")
        seen.add((route, atom))
        incomplete = {"open", "partial", "blocked"}
        require(item["previous_status"] in incomplete and item["previous_status"] != item["status"]
                and item["status"] in incomplete | {"complete"},
                "invalid change from a graded migration status")
        require(isinstance(item["scope_review"], str) and re.fullmatch(r"[0-9a-f]{40}:.+", item["scope_review"]),
                "a reassessment needs an immutable scope review")
        if item["status"] == "complete":
            require((route + ":" + atom, item["scope_review"].split(":", 1)[0]) in finished,
                    "completion review must match the proof update for this route atom")
        weight = item["weight"]
        score(weight, "reassessed atom weight", total)
        require(weight > 0, "reassessed atom weight must be positive")
        for prefix, sign in (("previous_", -1), ("", 1)):
            grade = item[prefix + "grade"]
            allowed = {Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)} if item[prefix + "status"] == "partial" else {0, Fraction(1, 4)}
            if item[prefix + "status"] == "complete":
                allowed = {1}
            require(type(grade) in (int, Fraction) and grade in allowed, "invalid reassessed grade")
            require(type(item[prefix + "main_only"]) is bool, "invalid reassessed evidence availability")
            changes[""][route] += sign * weight * grade
            if item[prefix + "main_only"]:
                changes["main_only_"][route] += sign * weight * grade
    if "main_publication" in assessment:
        for route, weight in published_completions(assessment["main_publication"], seen).items():
            changes["main_only_"][route] += weight
    for kind, key in (("", "route_scores"), ("main_only_", "main_only_route_scores")):
        values = {}
        for name in ("previous_" + kind + "route_scores_rational", "graded_" + kind + "increment_rational",
                     "revised_" + kind + "route_scores_rational"):
            require(isinstance(revision.get(name), dict) and set(revision[name]) == route_ids,
                    "scoring_revision." + name + ": routes disagree")
            values[name] = {route: rational_score(revision[name][route], "scoring_revision." + name + "." + route, total)
                            for route in route_ids}
        for route in route_ids:
            require(values["previous_" + kind + "route_scores_rational"][route]
                    + values["graded_" + kind + "increment_rational"][route]
                    == values["revised_" + kind + "route_scores_rational"][route]
                    and values["revised_" + kind + "route_scores_rational"][route] + changes[kind][route]
                    == assessment[key][route],
                    "assessment: previous plus graded increment disagrees with the copied " + key)
    fields(assessment, ("route_credit_breakdown", "grade_counts"), "graded assessment")
    for route in route_ids:
        record = assessment["route_credit_breakdown"].get(route)
        fields(record, ("completed_weight", "graded_incomplete_credit"), "route_credit_breakdown." + route)
        score(record["completed_weight"], "completed_weight", total)
        score(record["graded_incomplete_credit"], "graded_incomplete_credit", total)
        require(record["completed_weight"] + record["graded_incomplete_credit"] == assessment["route_scores"][route],
                "assessment: completed weight plus graded credit disagrees with the route score")
        counts = assessment["grade_counts"].get(route)
        require(isinstance(counts, dict) and set(counts) == {"1", "3/4", "1/2", "1/4", "0"}
                and all(type(n) is int and n >= 0 for n in counts.values())
                and sum(counts.values()) == assessment["atomic_gate_count"],
                "assessment: grade counts disagree with the atomic gate count")


def validate_physical_assessment(assessment, route_ids):
    """Rebuild the differences from the published 1.7 assessment, independently of the scorer."""
    folder = ROOT / "n1/milestones"
    old_raw = (folder / "history/map_1_7_0/assessment.json").read_bytes()
    plan_raw = (folder / "physical_suppliers_1_8.json").read_bytes()
    require(git_blob_sha(old_raw) == "a06c2be09df004f1d1d0dbab72773c59c39ba393"
            and git_blob_sha(plan_raw) == "963b72c64a4449272cc05c9fcee65cdffa507bcb",
            "physical criteria or previous assessment pin mismatch")
    old = json.loads(old_raw, parse_float=Fraction)
    plan = json.loads(plan_raw, parse_float=Fraction)
    require(route_ids == set(old["route_scores"]), "physical routes disagree")
    rev = assessment["scoring_revision"]
    supplement = rev.get("overlap_edge_update")
    updates = [(plan, plan["main"] + ":n1/milestones/physical_suppliers_scope_1_8.md")]
    if supplement is not None:
        raw = (folder / "overlap_edge_1_8.json").read_bytes()
        require(git_blob_sha(raw) == "890e5dcaa5a185133084779751722431a42ee1d1", "unexpected overlap edge decisions")
        edge = json.loads(raw, parse_float=Fraction)
        review = edge["main"] + ":n1/research/overlap_adjoint_20261205/overlap_edge_scope_dec23.md"
        require(supplement == dict(plan_blob=git_blob_sha(raw), previous_main=plan["main"],
                    previous_ledger_blob=edge["previous_ledger_blob"],
                    previous_assessment_blob=edge["previous_assessment_blob"],
                    previous_implementation_review={
                        "reviewer": "/root/map18_implementation",
                        "candidate": "4d6713a5f2e837a9cff1c742a29b59d269b4e09b",
                        "commit": "719c47b8d8d5531edf84302d9c512f2b88462ce3",
                        "path": "n1/milestones/physical_implementation_review_1_8.md",
                        "blob_sha": "f5b1562507b9ec037efb59b5f5e928a357eb0a24",
                    },
                    scope_review=review) and rev["date"] == edge["date"],
                "incorrect previous 1.8 record or overlap scope pin")
        try:
            runpy.run_path(str(folder / "published_pin.py"))["verify_review"](
                supplement["previous_implementation_review"])
        except (ValueError, OSError, TypeError, KeyError, AttributeError) as exc:
            raise Invalid("initial 1.8 review pin failed: " + str(exc)) from exc
        updates.append((edge, review))
    require(rev["from_map_version"] == "1.7.0" and rev["to_map_version"] == "1.8.0"
            and rev["parent_commit"] == updates[-1][0]["main"]
            and rev["criteria_and_decisions_blob"] == git_blob_sha(plan_raw)
            and rev["previous_assessment_blob"] == git_blob_sha(old_raw)
            and rev["prior_graded_revision"] == old["scoring_revision"],
            "incorrect physical revision or historical graded audit")
    require((rev["review_status"], rev["distinct_code_review"], assessment["assessment_state"])
            in {("pending", "pending", "proposed"), ("accepted", "accepted", "reviewed")},
            "implementation review and assessment state disagree")
    if assessment["assessment_state"] == "reviewed":
        try:
            runpy.run_path(str(folder / "published_pin.py"))["verify_review"](
                rev["implementation_review"], edge=supplement is not None)
        except (ValueError, OSError, TypeError, KeyError, AttributeError) as exc:
            raise Invalid("implementation review pin failed: " + str(exc)) from exc
    else:
        require("implementation_review" not in rev, "pending assessment contains a review claim")
    require(rev["scope_review"] == updates[0][1], "incorrect physical scope review")
    return validate_physical_changes(assessment, route_ids, old, updates)


FROZEN_LEDGERS = {
    "1.7.0": "f0cdf8ab520c34c9612c20eecc07db6262ac2d47",
    "1.8.0": "edf4fd270222e0da120ab733e1a38cecb2776d84",
    "1.9.0": "fa09dbcbf3bb8b77067d9447c0fcdf8374d5b1de",
    "1.10.0": "50548c95a75b0d77e6e10754851c40175723cd47",
    "1.11.0": "49c1b7b4a53fee34f25610a498d6141cf4ab53c0",
}
SPIN_HISTORY = "n1/milestones/history/map_1_11_0_mixed/"
SPIN_PLAN = "30764fb040f5d5f30a38180642aa8b5bdc6d2245"
GRADE_HISTORY = "n1/milestones/history/map_1_12_0/"
GRADE_LEDGER_BLOB = "d0211bca7fc5ae5ad32ab665b30d654d1ef4fca1"
GRADE_ASSESSMENT_BLOB = "e7e0b1e3f188b5c5e3974c470a75c2c2e62566a5"
GRADE_PLAN = "fddb250eafe296d8d5391dd9bd6233a43b26f40d"
GRADE_PLAN_FILE = "overlap_partial_grade_1_13.json"
GRADE_MAIN = {"commit": "22f2540e8a02c5f8868e7d11b88dc50c0c5981b6",
              "tree": "4b0a883eba32831ff115c425c633c2c1834b0562"}
GRADE_WEIGHTS = {"D04.2": Fraction(4, 5), "D07.2": Fraction(4, 5),
                 "D10.2": Fraction(8, 5), "E09": Fraction(1), "E11": Fraction(1), "F01": Fraction(1)}
GRADE_REASON = ("Six cross-family reviewed non-default partial grades on the existing four-axis antiperiodic "
                "overlap route; no criterion, status, weight, or completed-weight change.")
GRADE_PROOF_SECTIONS = {
    "overlap_composite_products_dec25.md": "Theorems 2, 4, 5; §4; (16), (18)",
    "overlap_antiperiodic_tags_dec25.md": "§§3–6; Theorems 1–3",
    "overlap_antiperiodic_common_dec25.md": "§1; §4",
    "overlap_supercurrent_separated_dec25.md": "Theorems 3–4; (18)",
    "overlap_supercharge_action_dec25.md": "Theorem 4",
    "overlap_physical_charges_dec25.md": "Theorems 1–4; Lemma 2; §§2–7",
    "overlap_energy_bounds_dec25.md": "Theorems 2–5; (16)–(20)",
    "overlap_clustered_sectors_dec25.md": "Theorems 1–2; §6",
}


def validate_local_products_assessment(assessment, route_ids):
    return validate_refined_assessment(
        assessment, route_ids, "1.8.0", "1.9.0", "local_products", "products", "/root/map19_implementation",
        "041d9a5377d119e7603995259094393e45c4dec1", "7b9b94e5e071c1d98488bdcff50b33c2c11051e6")


def validate_ordered_ward_assessment(assessment, route_ids):
    return validate_refined_assessment(
        assessment, route_ids, "1.9.0", "1.10.0", "ordered_ward", "ward", "/root/map110_implementation",
        "9fb9dd4c256f9434be04ac941f4e019d0c9f8340", "680f262861aad380d5eed4ce65ece0981bd57d8a")


def validate_spectral_sources_assessment(assessment, route_ids):
    return validate_refined_assessment(
        assessment, route_ids, "1.10.0", "1.11.0", "spectral_sources", "spectral", "/root/map111_implementation",
        "91c3949c33e68249382b01a0407102ee55e66b70", "046f7bfc8a9d935daf93cfcbb5a3f40860236d42")


def overlap_update(folder, expected, updates, *, name, digest, archive, receipt, scope_path):
    """Rebuild a same-map supplement from its exact reviewed and published predecessor."""
    raw = (folder / f"{name}_1_11.json").read_bytes()
    require(git_blob_sha(raw) == digest, "unexpected decision for " + name)
    update = json.loads(raw, parse_float=Fraction)
    pins = runpy.run_path(str(folder / "published_pin.py"))
    try:
        pins["verify_" + name.removeprefix("overlap_") + "_inputs"](update)
        history = folder / ("history/map_1_11_0_" + archive)
        prior = json.loads((history / "assessment.json").read_bytes(), parse_float=Fraction)
        original = prior["scoring_revision"]
        pins["verify_review"](original["implementation_review"], **{receipt: True})
    except (ValueError, OSError, TypeError, KeyError, AttributeError) as exc:
        raise Invalid(name + " input pin failed: " + str(exc)) from exc
    count = sum(len(batch["decisions"]) for batch, _ in updates)
    require(isinstance(expected["proof_decisions"], list)
            and original == dict(expected, review_status="accepted", distinct_code_review="accepted",
                                 implementation_review=original["implementation_review"],
                                 proof_decisions=expected["proof_decisions"][:count])
            and prior["assessment_state"] == "reviewed", "prior spectral decisions changed")
    scope = update["main"] + ":n1/research/overlap_adjoint_20261205/" + scope_path
    expected[name + "_update"] = dict(
        plan_blob=digest, previous_main=updates[-1][0]["main"], previous_ledger_blob=update["previous_ledger_blob"],
        previous_assessment_blob=update["previous_assessment_blob"],
        previous_implementation_review=original["implementation_review"], scope_review=scope)
    expected.update(date=update["date"], parent_commit=update["main"])
    updates.append((update, scope))


def spectral_evidence_audit(old, frontier, updates, revision):
    """Rebuild the proof lists from the old leaves and the signed evidence schedule."""
    active = ["wilson_majorana", "adjoint_overlap"]
    historical = ["native_original", "native_corners"]
    sources = {s["id"]: s for s in old["evidence"]}
    plan = updates[0][0]
    latest = updates[-1][0]
    ids = dict(plan["retained_references"])
    for packet in (p for batch, _ in updates for p in batch["packets"].values()):
        commit = packet["commit"]
        for key, ref in packet["sources"].items():
            identity = commit + ":" + ref["path"]
            require(key not in ids and identity not in sources, "duplicate spectral reference")
            ids[key] = identity
            sources[identity] = dict(ref, id=identity, availability="assessed_main", commit=commit,
                                     pull_request=packet["pull_request"],
                                     url=f'https://github.com/{old["repository"]}/blob/{commit}/{ref["path"]}')
    for identity in ids.values():
        record = sources[identity]
        require(record["availability"] == "assessed_main" and
                git_blob_sha((ROOT / record["path"]).read_bytes()) == record["blob_sha"],
                "incorrect spectral source or availability")
    live = json.loads((ROOT / "n1/milestones/ledger.json").read_bytes(), parse_float=Fraction)
    if live["map_version"] in {"1.12.0", "1.13.0"}:
        # Successor maps have separate checks; the 1.11 history stays frozen.
        raw = (ROOT / SPIN_HISTORY / "ledger.json").read_bytes()
        require(git_blob_sha(raw) == FROZEN_LEDGERS["1.11.0"], "archived 1.11.0 ledger changed")
        live = json.loads(raw, parse_float=Fraction)
    require(live["map_version"] == "1.11.0" and live["scoring_revision"] == revision
            and live["assessed_main"] == latest["main"] and live["assessed_main_tree"] == latest["tree"]
            and live["evidence"] == list(sources.values()), "spectral ledger and reviewed sources disagree")
    projected = {}
    for mid, (node, weight) in frontier.items():
        if mid in plan["criteria"]:
            first = Fraction(plan["criteria"][mid]["first_units"], 5)
            projected[mid + ".1"] = copy.deepcopy(node), first
            projected[mid + ".2"] = copy.deepcopy(node), weight - first
        else:
            projected[mid] = copy.deepcopy(node), weight
    last_rows = {}
    for batch, scope in updates:
        changed = set()
        for row in batch.get("partial_evidence", []) + batch["decisions"]:
            atom, route = row["atom"], row["route"]
            require((route, atom) not in changed and route in active, "invalid spectral review list")
            changed.add((route, atom))
            state = projected[atom][0]["routes"][route]
            require(state["status"] == "partial" and "grade" not in state, "incorrect partial predecessor")
            refs = [r["source"] for r in state["closure_evidence"]]
            new = [ids[key] for key in row["references"]]
            if "packet" in row:
                state["status"] = "complete"
                refs = new
                require(any(sources[k]["kind"] == "proof_note" and
                            sources[k]["commit"] == batch["packets"][row["packet"]]["commit"] for k in refs),
                        "missing primary spectral evidence")
            else:
                refs.extend(k for k in new if k not in refs)
            state["closure_evidence"] = [{"source": k} for k in refs + [scope]]
            last_rows[route, atom] = row

    actual = {}
    def collect(node, weight):
        if "credit_parts" not in node:
            require(node["id"] not in actual, "duplicate spectral leaf")
            actual[node["id"]] = node, weight
            return
        for child in node["credit_parts"]:
            collect(child, Fraction(child["credit_units"], node["credit_divisor"]))

    for parent in live["milestones"]:
        collect(parent, Fraction(parent["weight"]))
    require(set(actual) == set(projected), "wrong spectral frontier")
    for atom, (node, weight) in projected.items():
        current, budget = actual[atom]
        require(budget == weight and set(current["routes"]) == set(node["routes"]), "spectral budget changed")
        for route, state in node["routes"].items():
            supplied = current["routes"][route]
            require(state["status"] == supplied["status"] and "grade" not in supplied
                    and [r["source"] for r in state["closure_evidence"]] ==
                        [r["source"] for r in supplied["closure_evidence"]],
                    "incorrect spectral status or direct evidence on " + route + " " + atom)
    for row in last_rows.values():
        refs = actual[row["atom"]][0]["routes"][row["route"]]["closure_evidence"]
        require(refs[-1]["sections"] == row["scope_section"] and sources[refs[-1]["source"]]["kind"] == "scope_review"
                and all(sources[r["source"]]["availability"] == "assessed_main" for r in refs),
                "missing spectral scope or main evidence")

    for batch, scope in updates[1:]:
        for row in batch["decisions"]:
            state = actual[row["atom"]][0]["routes"][row["route"]]
            require(state["completion_status_review"] == scope and state["closure_note"] == row["finding"]
                    and state["hypothesis_checks"] == row["hypotheses"] and state["excluded_claims"] == [row["excluded"]]
                    and state["remaining_condition"] == "" and state["next_action"] == row["next"],
                    "scope or exclusions changed for " + row["atom"])

            if "conjunction" in row:
                claim = row["conjunction"]
                group = next(m for m in live["milestones"] if m["id"] == claim["parent"])
                parent = group["routes"][row["route"]]
                require(parent == dict(state, closure_note=claim["finding"], closure_evidence=[
                    dict(ref, scope="Joint proof and review of all parts of " + group["id"])
                    for ref in state["closure_evidence"]]), "incorrect aggregate evidence")
                require(all(p["routes"][row["route"]]["status"] == "complete" for p in group["credit_parts"]),
                        "incomplete direct child of " + group["id"])

    def audit(records):
        results = {}
        for route in active + historical:
            missing = {"empty": {}, "no_proof_note": {}}
            for atom, (item, weight) in records.items():
                state = item["routes"][route]
                require("grade" not in state, "unexpected nondefault grade")
                credit = weight * {"complete": 1, "partial": Fraction(1, 2),
                                   "open": 0, "blocked": 0}[state["status"]]
                if not credit:
                    continue
                kinds = {sources[x["source"]]["kind"] for x in state["closure_evidence"]}
                if not kinds:
                    missing["empty"][atom] = credit
                if "proof_note" not in kinds:
                    missing["no_proof_note"][atom] = credit
            results[route] = {}
            for kind, by_atom in missing.items():
                total = sum(by_atom.values(), Fraction())
                results[route][kind] = dict(atoms=sorted(by_atom),
                    credit=dict(numerator=total.numerator, denominator=total.denominator))
        return results

    current = audit(actual)
    require(all(not current[r]["no_proof_note"]["atoms"] for r in active), "unproved spectral credit")
    return dict(active_routes=active, historical_routes=historical, frozen=audit(frontier), live=current)


def validate_refined_assessment(assessment, route_ids, prior, version, name, receipt, reviewer, assessment_blob, plan_blob):
    """Verify reviewed decisions and provenance without importing the scorer."""
    folder = ROOT / "n1/milestones"
    previous = "history/map_" + prior.replace(".", "_") + "/assessment.json"
    suffix = version.rsplit(".", 1)[0].replace(".", "_")
    raw = (folder / previous).read_bytes()
    plan_raw = (folder / f"{name}_{suffix}.json").read_bytes()
    require(git_blob_sha(raw) == assessment_blob
            and git_blob_sha(plan_raw) == plan_blob,
            "refinement decisions or predecessor changed")
    old = json.loads(raw, parse_float=Fraction)
    plan = json.loads(plan_raw, parse_float=Fraction)
    require(assessment["map_version"] == version and old["map_version"] == prior
            and plan["inherited_version"] == prior, "incorrect refinement chain")
    require(route_ids == set(old["route_scores"]), "refinement routes disagree")
    rev = assessment["scoring_revision"]
    ref = plan["main"] + ":n1/milestones/"
    scope = ref + f"{name}_scope_{suffix}.md"
    reviewed = assessment["assessment_state"] == "reviewed"
    require(reviewed or assessment["assessment_state"] == "proposed", "invalid refinement review state")
    status = "accepted" if reviewed else "pending"
    expected = dict(
        from_map_version=prior, to_map_version=version, kind="graded_" + name,
        date=plan["date"], timezone="UTC", human_operator="Li Botao",
        implementation_author="OpenAI Codex GPT-6 /root", parent_commit=plan["main"],
        previous_assessed_main=old["scoring_revision"]["parent_commit"],
        previous_ledger_blob=FROZEN_LEDGERS[prior],
        previous_assessment_path=previous, previous_assessment_blob=git_blob_sha(raw),
        criteria_and_decisions_blob=git_blob_sha(plan_raw), criteria=ref + f"{name}_{suffix}.md",
        previous_route_scores_rational=old["route_scores_rational"],
        previous_main_only_route_scores_rational=old["main_only_route_scores_rational"],
        accounting_change_reason=plan["reason"], prior_graded_revision=old["scoring_revision"],
        scope_review=scope, criterion_reviewer=plan["criterion_reviewer"],
        review_status=status, distinct_code_review=status, proof_decisions=rev.get("proof_decisions"),
    )
    updates = [(plan, scope)]
    if version == "1.11.0":
        overlap_update(folder, expected, updates, name="overlap_means", archive="initial", receipt="spectral",
                       digest="7b7845ef2c1ed8b5a2253788625b7b180ac472db", scope_path="overlap_folded_scope_dec24.md")
        overlap_update(folder, expected, updates, name="overlap_step", archive="means", receipt="means",
                       digest="1cc07d4980987f23bfe565a0ab44bd907d7ba262",
                       scope_path="overlap_full_activities_scope_dec24.md")
        overlap_update(folder, expected, updates, name="overlap_trajectory", archive="step", receipt="step",
                       digest="56e594d01abec508322bdb96830022247dbe246d",
                       scope_path="overlap_occupied_scope_dec24.md")
        overlap_update(folder, expected, updates, name="overlap_induction", archive="trajectory", receipt="trajectory",
                       digest="bfeb43bdfe35c20c8b8e2ed0a64338e855418802",
                       scope_path="overlap_division_scope_dec25.md")
        overlap_update(folder, expected, updates, name="overlap_witness", archive="induction", receipt="induction",
                       digest="d4baa46ce2445224ae14c74a2b49738e538e4371",
                       scope_path="overlap_spectrum_scope_dec25.md")
        overlap_update(folder, expected, updates, name="overlap_mass", archive="witness", receipt="witness",
                       digest="866ab6394305e2ca6badf076476ef6c02d3ffbff",
                       scope_path="overlap_charged_scope_dec25.md")
        overlap_update(folder, expected, updates, name="overlap_mixed", archive="mass", receipt="mass",
                       digest="8204cd05c75cabe04be225227e941c1f492ad368",
                       scope_path="overlap_mixed_scope_dec25.md")
        receipt, reviewer = "mixed", "/root/heat_audit"
    if reviewed:
        record = rev.get("implementation_review")
        require(isinstance(record, dict) and set(record) == {"reviewer", "candidate", "path", "commit", "blob_sha"}
                and record["reviewer"] == reviewer,
                "missing or incorrect refinement implementation reviewer")
        try:
            runpy.run_path(str(folder / "published_pin.py"))["verify_review"](record, **{receipt: True})
        except (ValueError, OSError, TypeError, KeyError, AttributeError) as exc:
            raise Invalid("refinement implementation review pin failed: " + str(exc)) from exc
        expected["implementation_review"] = record
    require(rev == expected and isinstance(rev.get("proof_decisions"), list),
            "incorrect refinement revision, review or predecessor")
    return validate_physical_changes(assessment, route_ids, old, updates)


def validate_overlap_spin_assessment(assessment, route_ids):
    """Recount map 1.12.0 from the archived 1.11.0 publication and the plan, without the scorer."""
    folder = ROOT / "n1/milestones"
    documents = {}
    for name, file, digest in (
            ("before", ROOT / SPIN_HISTORY / "ledger.json", FROZEN_LEDGERS["1.11.0"]),
            ("old", ROOT / SPIN_HISTORY / "assessment.json", "74480f7f61baaab6f738fbcb93623d0b65e07c09"),
            ("plan", folder / "overlap_spin_1_12.json", SPIN_PLAN)):
        raw = file.read_bytes()
        require(git_blob_sha(raw) == digest, "spin decisions or predecessor changed")
        documents[name] = json.loads(raw, parse_float=Fraction)
    before, old, plan = (documents[k] for k in ("before", "old", "plan"))
    live = json.loads((folder / "ledger.json").read_bytes(), parse_float=Fraction)
    if live["map_version"] == "1.13.0":
        raw = (ROOT / GRADE_HISTORY / "ledger.json").read_bytes()
        require(git_blob_sha(raw) == GRADE_LEDGER_BLOB, "archived 1.12.0 ledger changed")
        live = json.loads(raw, parse_float=Fraction)
    rev = assessment["scoring_revision"]
    require("local_candidate" not in assessment and "publication" not in rev,
            "a local candidate of map 1.12.0 is not an assessment")
    require(route_ids == set(old["route_scores"]), "spin revision routes disagree")
    changed = plan["route"]
    active = ("wilson_majorana", "adjoint_overlap")
    require(live["map_version"] == "1.12.0" and live["scoring_revision"] == rev
            and live["assessed_main"] == rev["parent_commit"], "spin ledger and assessment disagree")

    def rational(value):
        value = Fraction(value)
        return {"numerator": value.numerator, "denominator": value.denominator}

    # The sources: the old list, then each packet of the plan in its order.
    sources = {s["id"]: s for s in before["evidence"]}
    ids = dict(plan["retained_references"])
    for packet in plan["packets"].values():
        for key, ref in packet["sources"].items():
            identity = packet["commit"] + ":" + ref["path"]
            require(key not in ids and identity not in sources, "duplicate spin source")
            ids[key] = identity
            sources[identity] = dict(
                ref, id=identity, availability="assessed_main", commit=packet["commit"],
                pull_request=packet["pull_request"],
                url=f'https://github.com/{before["repository"]}/blob/{packet["commit"]}/{ref["path"]}')
    require(live["evidence"] == list(sources.values()), "spin sources disagree with the plan")
    for identity in ids.values():
        require(sources[identity]["availability"] == "assessed_main" and git_blob_sha(
            (ROOT / sources[identity]["path"]).read_bytes()) == sources[identity]["blob_sha"], "spin source changed")
    pins = runpy.run_path(str(folder / "published_pin.py"))
    try:
        pins["verify_spin_sources"](plan, {"commit": live["assessed_main"], "tree": live["assessed_main_tree"]})
    except (ValueError, OSError, TypeError, KeyError) as exc:
        raise Invalid("spin sources are not on main: " + str(exc)) from exc

    def leaves(ledger):
        found = {}

        def collect(node, weight):
            if "credit_parts" not in node:
                require(node["id"] not in found, "duplicate spin leaf")
                found[node["id"]] = node, weight
            for child in node.get("credit_parts", []):
                collect(child, Fraction(child["credit_units"], node["credit_divisor"]))

        for parent in ledger["milestones"]:
            collect(parent, Fraction(parent["weight"]))
        return found

    first, last = leaves(before), leaves(live)
    require(list(first) == list(last), "the list of spin leaves changed")
    accepted = [d["atom"] for d in plan["decisions"]]
    lines = plan["lines"]
    for atom, (node, weight) in first.items():
        new, budget = last[atom]
        require(weight == budget and all(node[k] == new[k] for k in ("title", "acceptance")),
                "changed weight or clause of " + atom)
        for route, state in node["routes"].items():
            supplied = new["routes"][route]
            if route != changed:
                require(state == supplied, "changed another route on " + atom)
                continue
            require("grade" not in supplied and supplied["status"] == (
                        "complete" if atom in accepted else state["status"]), "unexpected status of " + atom)
            texts = supplied["hypothesis_checks"] + supplied["excluded_claims"]
            require(any(lines[k] in texts for k in ("H2", "H2_center")) and lines["H1"] in texts
                    and lines["X1"] in texts, "missing spin hypothesis on " + atom)
            require(all(r["source"] in sources for r in supplied["closure_evidence"]), "unknown source on " + atom)

    # The counts of the group reviews, against the archived statuses.
    tally = {}
    for atom, (node, _) in first.items():
        row = tally.setdefault(atom[0], {"complete": 0, "partial": 0})
        state = node["routes"][changed]["status"]
        require(state in row, "unexpected old status of " + atom)
        row[state] += 1
    require(tally == {letter: row for group in plan["retention_reviews"] for letter, row in group["leaves"].items()},
            "the leaf counts disagree with the group reviews")
    for group in plan["retention_reviews"]:
        require(all(ids[group["review"]] in {r["source"] for r in node["routes"][changed]["closure_evidence"]}
                    for atom, (node, _) in last.items() if atom[0] in group["letters"]), "missing group review")

    value = {"complete": Fraction(1), "partial": Fraction(1, 2), "open": Fraction(0), "blocked": Fraction(0)}

    def totals(records, states):
        full, merged, done = ({r: Fraction(0) for r in old["route_scores"]} for _ in range(3))
        coverage = [Fraction(0), Fraction(0)]
        for atom, (node, weight) in records.items():
            best = [Fraction(0), Fraction(0)]
            for route, state in node["routes"].items():
                require("grade" not in state, "unexpected nondefault grade")
                grade = value[states.get(atom, state["status"]) if route == changed else state["status"]]
                refs = state["closure_evidence"]
                there = all(sources[r["source"]]["availability"] == "assessed_main" for r in refs) and (
                    bool(refs) or route not in active)
                full[route] += weight * grade
                merged[route] += weight * grade * there
                done[route] += weight * (grade == 1)
                best = [max(best[0], grade), max(best[1], grade * there)]
            coverage = [a + weight * b for a, b in zip(coverage, best)]
        return dict(route_scores_rational={r: rational(v) for r, v in full.items()},
                    main_only_route_scores_rational={r: rational(v) for r, v in merged.items()},
                    completed_weight_rational={r: rational(v) for r, v in done.items()},
                    headline_score_rational=rational(max(full.values())),
                    cross_route_coverage_rational=rational(coverage[0]),
                    main_only_cross_route_coverage_rational=rational(coverage[1]))

    states = {atom: first[atom][0]["routes"][changed]["status"] for atom in accepted}
    require(set(states.values()) == {"partial"}, "expected default partial records before the spin decisions")
    stages = [dict(stage="before", map_version="1.11.0", **totals(first, {}), grade_changes=[]),
              dict(stage="transfer", map_version="1.12.0", **totals(last, states), grade_changes=[])]
    decisions = []
    for row in plan["decisions"]:
        atom, weight = row["atom"], first[row["atom"]][1]
        states[atom] = "complete"
        half = Fraction(1, 2)
        stages.append(dict(stage="decision " + atom, map_version="1.12.0", **totals(last, states), grade_changes=[dict(
            route=changed, atom=atom, weight=weight, previous_status="partial", status="complete",
            previous_grade=half, grade=1)]))
        proof, reviews = plan["packets"][row["proof_packet"]]["commit"], row["reviews"]
        refs = [sources[r["source"]] for r in last[atom][0]["routes"][changed]["closure_evidence"]]
        require(any(r["kind"] == "proof_note" and r["commit"] == proof for r in refs)
                and {ids[r["source"]] for r in reviews} <= {r["id"] for r in refs if r["kind"] == "scope_review"},
                "missing proof or scope review of " + atom)
        texts = last[atom][0]["routes"][changed]
        require({lines[k] for k in row["hypotheses"]} | set(row["further_hypotheses"]) <= set(texts["hypothesis_checks"])
                and {lines[k] for k in row["exclusions"]} | set(row["further_exclusions"])
                == set(texts["excluded_claims"]), "missing hypothesis or exclusion of " + atom)
        entry = dict(route=changed, atom=atom, weight=weight, prior_grade=half, grade=1, proof_commit=proof,
                     scope_review=ids[reviews[0]["source"]], reviewer=reviews[0]["reviewer"]["name"],
                     authors=row["authors"], attribution=row["attribution"].strip(),
                     cross_family_reading=ids.get(row["cross_family_reading"]),
                     scope_reviews=[dict(source=ids[r["source"]], sections=r["sections"], reviewer=r["reviewer"])
                                    for r in reviews])
        if "conjunction" in row:
            entry["parent_closed_by_conjunction"] = row["conjunction"]["parent"]
        decisions.append(entry)

    reviewed = assessment["assessment_state"] == "reviewed"
    require(reviewed or assessment["assessment_state"] == "proposed", "invalid spin review state")
    status = "accepted" if reviewed else "pending"
    prior = old["scoring_revision"]
    expected_revision = dict(
        from_map_version="1.11.0", to_map_version="1.12.0", kind="graded_overlap_spin", date=plan["date"],
        timezone=plan["timezone"], human_operator=plan["human_operator"],
        implementation_author=plan["implementation_author"], review_status=status, distinct_code_review=status,
        parent_commit=live["assessed_main"], previous_assessed_main=before["assessed_main"],
        previous_ledger_blob=FROZEN_LEDGERS["1.11.0"],
        previous_assessment_path="history/map_1_11_0_mixed/assessment.json",
        previous_assessment_blob="74480f7f61baaab6f738fbcb93623d0b65e07c09", criteria_and_decisions_blob=SPIN_PLAN,
        previous_route_scores_rational=old["route_scores_rational"],
        previous_main_only_route_scores_rational=old["main_only_route_scores_rational"],
        accounting_change_reason=plan["reason"], prior_graded_revision=prior, proof_decisions=decisions,
        criteria=ids[plan["criterion"]], scope_review=ids[plan["criterion_scope"]],
        **{k: plan[k] for k in ("criterion_author", "reading", "not_opened", "only_searched")},
        criterion_reviews=[{**r, "source": ids[r["source"]]} for r in plan["criterion_reviews"]],
        retention_reviews=[{**r, "review": ids[r["review"]], "notes": [
            {**n, "source": ids[n["source"]]} for n in r["notes"]]} for r in plan["retention_reviews"]],
        stages=stages)
    if reviewed:
        record = rev.get("implementation_review")
        try:
            pins["verify_review"](record, spin=True)
        except (ValueError, OSError, TypeError, KeyError, AttributeError) as exc:
            raise Invalid("spin implementation review pin failed: " + str(exc)) from exc
        expected_revision["implementation_review"] = record
    require(rev == expected_revision, "incorrect spin revision, stage or review")

    # The assessment: the old one with the listed changes and nothing else.
    expected = copy.deepcopy(old)
    expected.update(map_version="1.12.0", assessment_state=assessment["assessment_state"],
                    assessment_date=plan["date"], scoring_revision=rev)
    gain = Fraction(0)
    for row in plan["decisions"]:
        atom, weight = row["atom"], first[row["atom"]][1]
        others = [value[s["status"]] for r, s in first[atom][0]["routes"].items() if r != changed]
        require(max(others) <= Fraction(1, 2), "unexpected better record of another route")
        gain += weight / 2
        next(g for g in expected["categories"] if g["id"] == atom[0])["scores"][changed] += weight / 2
        expected["route_credit_breakdown"][changed]["completed_weight"] += weight
        expected["route_credit_breakdown"][changed]["graded_incomplete_credit"] -= weight / 2
        for key in ("status_counts", "atomic_status_counts"):
            expected[key][changed]["partial"] -= 1
            expected[key][changed]["complete"] += 1
        expected["grade_counts"][changed]["1/2"] -= 1
        expected["grade_counts"][changed]["1"] += 1
        for key in ("cross_route_coverage", "main_only_cross_route_coverage"):
            expected[key] += weight / 2
        if "conjunction" in row:
            top = expected["refined_milestones"][row["conjunction"]["parent"]]
            for key in ("part_route_statuses", "atomic_part_route_statuses"):
                top[key][atom][changed] = "complete"
                require(all(part[changed] == "complete" for part in top[key].values()), "open part of a closed parent")
            top["atomic_part_route_grades"][atom][changed] = "1"
            top["parent_route_statuses"][changed] = "complete"
            top["route_credit"][changed] += weight / 2
            top["route_credit_rational"][changed] = rational(top["route_credit"][changed])
            require(top["route_credit"][changed] == top["unchanged_parent_weight"], "unpaid parent weight")
        else:
            require("." not in atom and atom not in expected["refined_milestones"], "expected an unsplit gate")
    for prefix in ("", "main_only_"):
        key = prefix + "route_scores"
        expected[key][changed] += gain
        expected[key + "_rational"][changed] = rational(expected[key][changed])
        expected[prefix + "headline_score"] = max(expected[key].values())
    expected["headline_score_rational"] = rational(expected["headline_score"])
    expected["physical_supplier_audit"] = dict(
        no_new_proof_route_scores_rational=old["route_scores_rational"],
        no_new_proof_main_only_route_scores_rational=old["main_only_route_scores_rational"],
        accounting_only_score_increment_rational={r: rational(0) for r in route_ids},
        new_mathematical_score_increment_rational={r: rational(gain if r == changed else 0) for r in route_ids})

    def audit(records):
        result = {}
        for route in old["route_scores"]:
            missing = {"empty": {}, "no_proof_note": {}}
            for atom, (node, weight) in records.items():
                state = node["routes"][route]
                kinds = {sources[r["source"]]["kind"] for r in state["closure_evidence"]}
                credit = weight * value[state["status"]]
                if credit and not kinds:
                    missing["empty"][atom] = credit
                if credit and "proof_note" not in kinds:
                    missing["no_proof_note"][atom] = credit
            result[route] = {k: dict(atoms=sorted(v), credit=rational(sum(v.values(), Fraction())))
                             for k, v in missing.items()}
        return result

    direct = audit(last)
    require(all(not direct[r]["no_proof_note"]["atoms"] for r in active), "unproved active credit")
    expected["direct_evidence_audit"] = dict(
        active_routes=list(active), historical_routes=[r for r in old["route_scores"] if r not in active],
        frozen=audit(first), live=direct)
    require(assessment == expected, "inconsistent spin revision, review history or route arithmetic")
    return old



def grade_same(left, right):
    """Exact JSON semantic comparison, with no Boolean-as-number coercion."""
    if type(left) in (int, Fraction) and type(right) in (int, Fraction):
        return left == right
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return set(left) == set(right) and all(grade_same(v, right[k]) for k, v in left.items())
    if isinstance(left, list):
        return len(left) == len(right) and all(grade_same(a, b) for a, b in zip(left, right))
    return left == right


def grade_json_bytes(value):
    """Exact byte serialization for comparing candidate blobs in the receipt."""
    def encode(x, level=0):
        if isinstance(x, Fraction):
            return score_text(x)
        require(type(x) is not float, "binary floating point in grade receipt")
        pad = " " * (2 * (level + 1))
        end = " " * (2 * level)
        if isinstance(x, dict):
            if not x:
                return "{}"
            return "{\n" + ",\n".join(pad + json.dumps(str(k), ensure_ascii=False) + ": " + encode(v, level+1)
                                       for k,v in x.items()) + "\n" + end + "}"
        if isinstance(x, list):
            if not x:
                return "[]"
            return "[\n" + ",\n".join(pad + encode(v, level+1) for v in x) + "\n" + end + "]"
        return json.dumps(x, ensure_ascii=False, allow_nan=False)
    return (encode(value) + "\n").encode()

def grade_leaves(ledger):
    leaves = {}

    def collect(node, weight):
        require(set(node["routes"]) == {r["id"] for r in ledger["routes"]}, "grade leaf routes disagree")
        if "credit_parts" not in node:
            require(node["id"] not in leaves, "duplicate grade leaf")
            leaves[node["id"]] = node, weight
            return
        divisor = node["credit_divisor"]
        require(type(divisor) is int and divisor > 0, "invalid grade leaf divisor")
        children = node["credit_parts"]
        require(all(type(c["credit_units"]) is int and c["credit_units"] > 0 for c in children),
                "invalid grade child units")
        weights = [Fraction(c["credit_units"], divisor) for c in children]
        require(sum(weights, Fraction()) == weight, "grade child weights do not sum to parent")
        for child, part in zip(children, weights):
            collect(child, part)

    for parent in ledger["milestones"]:
        require(type(parent["weight"]) is int and parent["weight"] > 0, "invalid grade parent weight")
        collect(parent, Fraction(parent["weight"]))
    require(len(leaves) == 103 and sum(w for _, w in leaves.values()) == 100, "changed grade atomic budget")
    return leaves


def grade_totals(ledger):
    """Recount every route, independently of n1/milestones/manage.py."""
    from collections import Counter
    sources = {item["id"]: item for item in ledger["evidence"]}
    require(len(sources) == len(ledger["evidence"]), "duplicate grade evidence")
    route_ids = [r["id"] for r in ledger["routes"]]
    active = ["wilson_majorana", "adjoint_overlap"]
    historical = [r for r in route_ids if r not in active]
    defaults = {"complete": Fraction(1), "partial": Fraction(1, 2), "open": Fraction(), "blocked": Fraction()}
    scores = dict.fromkeys(route_ids, Fraction())
    main, complete = dict(scores), dict(scores)
    counts = {r: Counter() for r in route_ids}
    statuses = {r: Counter() for r in route_ids}
    categories = {c["id"]: dict(scores) for c in ledger["categories"]}
    coverage = main_coverage = Fraction()
    explicit = 0
    missing = {r: {"empty": {}, "no_proof_note": {}} for r in route_ids}

    def rational(value):
        value = Fraction(value)
        return {"numerator": value.numerator, "denominator": value.denominator}

    for atom, (leaf, weight) in grade_leaves(ledger).items():
        best = best_main = Fraction()
        for route, state in leaf["routes"].items():
            status = state["status"]
            require(status in defaults, "unknown grade status")
            value = state.get("grade", defaults[status])
            require(type(value) in (int, Fraction), "invalid grade number")
            grade = Fraction(value)
            require(grade == defaults[status] or (status == "partial" and grade in {Fraction(1,4), Fraction(3,4)})
                    or (status in {"open","blocked"} and grade == Fraction(1,4)), "grade disagrees with status")
            refs = state["closure_evidence"]
            kinds = {sources[r["source"]]["kind"] for r in refs}
            there = all(sources[r["source"]]["availability"] == "assessed_main" for r in refs)
            # Active routes must have nonempty direct proof evidence; preserve historical native rule.
            there &= bool(refs) or route in historical
            credit = weight * grade
            if credit and not refs:
                missing[route]["empty"][atom] = credit
            if credit and "proof_note" not in kinds:
                missing[route]["no_proof_note"][atom] = credit
                require(route in historical, "grade credit lacks active direct proof")
            scores[route] += credit
            categories[atom[0]][route] += credit
            main[route] += credit * there
            complete[route] += weight * (status == "complete")
            best = max(best, grade)
            best_main = max(best_main, grade * there)
            counts[route][str(grade)] += 1
            statuses[route][status] += 1
            explicit += "grade" in state
        coverage += weight * best
        main_coverage += weight * best_main
    audit = {r: {k: {"atoms": sorted(v), "credit": rational(sum(v.values(), Fraction()))}
                 for k,v in row.items()} for r,row in missing.items()}
    grade_counts = {r: {g: counts[r][g] for g in ("0","1","3/4","1/2","1/4")} for r in route_ids}
    return dict(scores=scores, main=main, complete=complete, grade_counts=grade_counts, statuses=statuses,
                categories=categories, coverage=coverage, main_coverage=main_coverage, explicit=explicit, audit=audit)


def validate_overlap_grade_assessment(assessment, route_ids, *, candidate=False):
    """Exact grade-only successor, independent from the milestone replay program.

    The archived 1.12.0 program, source and criterion checks run afterwards
    in the historical validation chain. A proposed map requires explicit
    candidate mode and cannot be accepted as a published assessment.
    """
    folder = ROOT / "n1/milestones"
    documents = {}
    for name, file, digest in (
            ("before", ROOT / GRADE_HISTORY / "ledger.json", GRADE_LEDGER_BLOB),
            ("old", ROOT / GRADE_HISTORY / "assessment.json", GRADE_ASSESSMENT_BLOB),
            ("plan", folder / GRADE_PLAN_FILE, GRADE_PLAN)):
        raw = file.read_bytes()
        require(git_blob_sha(raw) == digest, "grade predecessor or decision plan changed")
        documents[name] = json.loads(raw, parse_float=Fraction)
    before, old, plan = (documents[k] for k in ("before", "old", "plan"))
    live = json.loads((folder / "ledger.json").read_bytes(), parse_float=Fraction)
    require(before["map_version"] == old["map_version"] == "1.12.0" and live["map_version"] == "1.13.0",
            "incorrect grade predecessor or successor")
    require(route_ids == set(old["route_scores"]), "grade revision routes disagree")
    require(plan["source_main"] == GRADE_MAIN["commit"] and plan["frozen"] == {
                "map": "1.12.0", "ledger_blob": GRADE_LEDGER_BLOB, "assessment_blob": GRADE_ASSESSMENT_BLOB}
            and plan["refused"] == ["D03.2.2", "D09", "D12"], "grade plan source or rejected set changed")
    require(live["assessed_main"] == GRADE_MAIN["commit"] and live["assessed_main_tree"] == GRADE_MAIN["tree"],
            "grade ledger assessed-main mismatch")
    changed = "adjoint_overlap"
    reviewed = assessment["assessment_state"] == "reviewed"
    require(reviewed or (candidate and assessment["assessment_state"] == "proposed"),
            "pending grade map requires explicit candidate mode")
    require(not (candidate and reviewed), "reviewed grade map does not use candidate mode")
    status = "accepted" if reviewed else "pending"
    require(live["scoring_revision"] == assessment["scoring_revision"], "grade ledger revision disagrees with assessment")

    pins = runpy.run_path(str(folder / "partial_grade_published_pin.py"))
    try:
        pins["verify_grade_sources"](plan, GRADE_MAIN)
    except (ValueError, OSError, TypeError, KeyError, AttributeError) as exc:
        raise Invalid("grade source pins failed: " + str(exc)) from exc

    expected_ledger = copy.deepcopy(before)
    expected_ledger.update(map_version="1.13.0", assessment_date="2026-12-25",
                           assessed_main=GRADE_MAIN["commit"], assessed_main_tree=GRADE_MAIN["tree"])
    expected_ledger["scoring_revision_history"].append(copy.deepcopy(before["scoring_revision"]))
    registered = {r["id"]:r for r in before["evidence"]}
    ids = {}
    for name, source in plan["sources"].items():
        identity = source["id"]
        require(identity == source["commit"] + ":" + source["path"] and source["availability"] == "assessed_main"
                and git_blob_sha((ROOT / source["path"]).read_bytes()) == source["blob_sha"],
                "grade source metadata or bytes changed")
        if identity in registered:
            require(grade_same(registered[identity],source),"existing grade source changed")
        else:
            require(not any(s["path"] == source["path"] and s["blob_sha"] == source["blob_sha"]
                            and s["availability"] == "assessed_main" for s in registered.values()),
                    "duplicated exact grade source")
            expected_ledger["evidence"].append(copy.deepcopy(source))
            registered[identity] = source
            if source["commit"] not in expected_ledger["main_evidence_commits"]:
                expected_ledger["main_evidence_commits"].append(source["commit"])
        ids[name]=identity
    require(plan["sources"][plan["arithmetic"]]["kind"] == "status_note"
            and plan["sources"][plan["proposal"]]["kind"] == "status_note", "grade provenance kind changed")

    def rational(value):
        value = Fraction(value)
        return {"numerator": value.numerator, "denominator": value.denominator}

    leaves = grade_leaves(expected_ledger)
    decisions = []
    require(len(plan["decisions"]) == 6 and {row["atom"] for row in plan["decisions"]} == set(GRADE_WEIGHTS),
            "invalid grade decision frontier")
    for row in plan["decisions"]:
        atom = row["atom"]
        leaf, weight = leaves[atom]
        st = leaf["routes"][changed]
        require(weight == GRADE_WEIGHTS[atom] == Fraction(row["weight"])
                and row["route"] == changed and row["status"] == st["status"] == "partial"
                and Fraction(row["prior_grade"]) == Fraction(1,2) and Fraction(row["grade"]) == Fraction(3,4)
                and all(k not in st for k in ("grade", "grade_basis", "grade_review")),
                "grade change cannot promote status or change weight: " + atom)
        require(row["reviewer_family"].strip().casefold() != row["author_family"].strip().casefold()
                and row["reviewer"].strip() and row["grade_basis"].strip()
                and plan["sources"][row["review"]]["kind"] == "scope_review"
                and row["review_receipt"]["commit"] == plan["sources"][row["review"]]["commit"]
                and row["proofs"] and all(plan["sources"][p]["kind"] == "proof_note" for p in row["proofs"]),
                "missing grade scientific proof or cross-family review: " + atom)

        def ref(name, sections, scope):
            return dict(source=ids[name], sections=sections, scope=scope)

        review = ref(row["review"], row["review_sections"], "Independent cross-family grade scope review for " + atom)
        arithmetic = ref(plan["arithmetic"], "Corrected atomic weights and candidate accounting",
                         "Arithmetic receipt only; no scientific proof or publication")
        evidence = [review, arithmetic]
        if atom != "F01":
            evidence.append(ref(plan["proposal"], "Sections 1–3; " + atom,
                                "Original author proposal; superseded arithmetic"))
        closure = [ref(p, GRADE_PROOF_SECTIONS[p], "Proof support within the independently reviewed " + atom + " scope only")
                   for p in row["proofs"]] + [review]
        st["closure_evidence"].extend(x for x in closure if not any(q["source"] == x["source"] for q in st["closure_evidence"]))
        st.update(grade=Fraction(3,4), grade_basis=row["grade_basis"],
                  grade_review=dict(reviewer=row["reviewer"], reviewer_family=row["reviewer_family"],
                                    author_family=row["author_family"], evidence=evidence))
        decisions.append(dict(route=changed, atom=atom, weight=weight, prior_grade=Fraction(1,2), grade=Fraction(3,4),
                              scope_review=ids[row["review"]], review_receipt=row["review_receipt"],
                              status="partial", prior_status="partial"))

    rev = dict(from_map_version="1.12.0", to_map_version="1.13.0", kind="graded_scope_reassessment",
               date="2026-12-25", timezone="UTC", human_operator="Li Botao",
               implementation_author="OpenAI Dot (GPT-6 family) /root/fractional_replay_design",
               review_status=status, distinct_code_review=status, parent_commit=GRADE_MAIN["commit"],
               previous_assessed_main=before["assessed_main"], source_main=GRADE_MAIN["commit"],
               previous_ledger_blob=GRADE_LEDGER_BLOB, previous_assessment_path="history/map_1_12_0/assessment.json",
               previous_assessment_blob=GRADE_ASSESSMENT_BLOB, criteria_and_decisions_blob=GRADE_PLAN,
               previous_route_scores_rational=old["route_scores_rational"],
               previous_main_only_route_scores_rational=old["main_only_route_scores_rational"],
               accounting_change_reason=GRADE_REASON, prior_graded_revision=before["scoring_revision"],
               arithmetic_receipt=ids[plan["arithmetic"]], proof_decisions=decisions)
    if reviewed:
        record = assessment["scoring_revision"].get("implementation_review")
        try:
            verified = pins["verify_review"](record, plan=plan)
            pins["verify_grade_programs"](verified)
        except (ValueError, OSError, TypeError, KeyError, AttributeError) as exc:
            raise Invalid("grade implementation receipt or reviewed bytes failed: " + str(exc)) from exc
        rev["implementation_review"] = record
    expected_ledger["scoring_revision"] = rev
    require(grade_same(expected_ledger, live), "grade ledger changed prior or unreviewed records")

    # Recount both ledgers independently, including native main-only availability
    # and a strictly nonempty evidence list for credited active gates.
    prior, actual = grade_totals(before), grade_totals(live)
    gain = sum(GRADE_WEIGHTS.values(), Fraction()) / 4
    require(gain == Fraction(31,20) and prior["explicit"] == 0 and actual["explicit"] == 6
            and actual["statuses"] == prior["statuses"] and actual["complete"] == prior["complete"],
            "grade change alters completion or statuses")
    for route in route_ids:
        delta = gain if route == changed else 0
        require(prior["scores"][route] == old["route_scores"][route]
                and prior["main"][route] == old["main_only_route_scores"][route]
                and prior["complete"][route] == old["route_credit_breakdown"][route]["completed_weight"]
                and actual["scores"][route] == prior["scores"][route] + delta
                and actual["main"][route] == prior["main"][route] + delta,
                "grade totals or main availability disagree for " + route)
    require(actual["coverage"] == prior["coverage"]+gain and actual["main_coverage"] == prior["main_coverage"]+gain,
            "grade coverage changed unexpectedly")

    expected = copy.deepcopy(old)
    expected.update(map_version="1.13.0", assessment_state=assessment["assessment_state"],
                    assessment_date=rev["date"], scoring_revision=rev,
                    route_scores=actual["scores"], main_only_route_scores=actual["main"],
                    headline_score=max(actual["scores"].values()), main_only_headline_score=max(actual["main"].values()),
                    cross_route_coverage=actual["coverage"], main_only_cross_route_coverage=actual["main_coverage"],
                    grade_counts=actual["grade_counts"], explicit_grade_count=actual["explicit"])
    expected["route_scores_rational"] = {r:rational(v) for r,v in actual["scores"].items()}
    expected["main_only_route_scores_rational"] = {r:rational(v) for r,v in actual["main"].items()}
    expected["headline_score_rational"] = rational(expected["headline_score"])
    expected["route_credit_breakdown"] = {r:dict(completed_weight=actual["complete"][r],
                                                graded_incomplete_credit=actual["scores"][r]-actual["complete"][r])
                                           for r in route_ids}
    for category in expected["categories"]:
        category["scores"]=actual["categories"][category["id"]]
    for atom, weight in GRADE_WEIGHTS.items():
        if "." not in atom:
            require(atom not in expected["refined_milestones"], "unexpected split grade parent")
            continue
        parent = expected["refined_milestones"][atom.split(".")[0]]
        require(parent["atomic_part_route_grades"][atom][changed] == "1/2"
                and parent["atomic_part_route_statuses"][atom][changed] == "partial"
                and not parent["nested_refinements"], "unexpected grade parent state")
        parent["atomic_part_route_grades"][atom][changed] = "3/4"
        parent["route_credit"][changed] += weight/4
        parent["route_credit_rational"][changed] = rational(parent["route_credit"][changed])
    expected["direct_evidence_audit"] = dict(
        active_routes=["wilson_majorana", changed],
        historical_routes=[r for r in old["route_scores"] if r not in {"wilson_majorana", changed}],
        frozen=prior["audit"], live=actual["audit"])
    expected["physical_supplier_audit"] = dict(
        no_new_proof_route_scores_rational=old["route_scores_rational"],
        no_new_proof_main_only_route_scores_rational=old["main_only_route_scores_rational"],
        accounting_only_score_increment_rational={r:rational(0) for r in route_ids},
        new_mathematical_score_increment_rational={r:rational(0) for r in route_ids},
        scope_grade_score_increment_rational={r:rational(gain if r == changed else 0) for r in route_ids})
    require(grade_same(assessment, expected), "grade assessment differs from exact independent recount")
    if reviewed:
        # A valid receipt must bind the exact pending candidate, not merely
        # an implementation program or a different same-score assessment.
        bare_ledger, bare_assessment = copy.deepcopy(live), copy.deepcopy(assessment)
        for value in (bare_ledger, bare_assessment):
            rv = value["scoring_revision"]
            rv.update(review_status="pending", distinct_code_review="pending")
            rv.pop("implementation_review")
        bare_assessment["assessment_state"] = "proposed"
        for name, value in (("ledger.json", bare_ledger), ("assessment.json", bare_assessment)):
            require(verified["n1/milestones/" + name] == git_blob_sha(grade_json_bytes(value)),
                    "grade receipt reviewed another pending " + name)
        for name in ("n1/milestones/" + GRADE_PLAN_FILE, pins["GRADE_SOURCES_PIN"],
                     *(pins["ARCHIVE"] + "/" + item for item in pins["FROZEN"])):
            require(verified[name] == git_blob_sha((ROOT / name).read_bytes()),
                    "grade receipt reviewed another source/archive pin: " + name)
    return old


def validate_physical_changes(assessment, route_ids, old, updates):
    """Recompute each default-grade increment, all leaf counts and each route's exact budget."""
    rev = assessment["scoring_revision"]
    plan = updates[0][0]
    # Read the pinned predecessor to recover actual weights, native vacancies
    # and evidence. Aggregate 1.9 statuses cannot stand in for nested leaves.
    previous = old["map_version"]
    base = ROOT / "n1/milestones/history" / ("map_" + previous.replace(".", "_"))
    raw = (base / "ledger.json").read_bytes()
    require(git_blob_sha(raw) == FROZEN_LEDGERS[previous], "physical predecessor ledger changed")
    ledger = json.loads(raw, parse_float=Fraction)
    sources = {item["id"]: item for item in ledger["evidence"]}
    frontier = {}

    def collect(node, budget):
        if "credit_parts" not in node:
            frontier[node["id"]] = node, budget
            return
        for part in node["credit_parts"]:
            collect(part, Fraction(part["credit_units"], node["credit_divisor"]))

    for parent in ledger["milestones"]:
        collect(parent, Fraction(parent["weight"]))
    allowed = {mid + ".1": Fraction(rule["first_units"], 5) for mid, rule in plan["criteria"].items()}
    # A signed decision can also discharge an existing, unsplit top-level gate.
    direct = {}
    conjunctions = {}
    approved = {}
    for batch, review in updates:
        for row in batch["decisions"]:
            pair = row["route"], row["atom"]
            if "." not in row["atom"]:
                mid = row["atom"]
                require(mid in frontier and mid not in plan["criteria"] and mid not in direct,
                        "expected one direct decision on an unsplit milestone")
                direct[mid] = row["route"]
                allowed[mid] = frontier[mid][1]
            if "conjunction" in row:
                mid, parent = row["atom"], row["conjunction"]["parent"]
                require(mid in frontier and mid not in allowed and mid not in plan["criteria"]
                        and parent in old["refined_milestones"] and parent not in conjunctions
                        and mid in old["refined_milestones"][parent]["part_route_statuses"],
                        "expected a distinct existing direct child for the reviewed conjunction")
                conjunctions[parent] = pair
                allowed[mid] = frontier[mid][1]
            require(pair not in approved, "duplicate physical acceptance")
            approved[pair] = (batch["packets"][row["packet"]]["commit"], row["reviewer"], review)
    require(all(isinstance(item, dict) and set(item) == {
                "route", "atom", "proof_commit", "scope_review", "reviewer", "prior_grade", "grade", "weight"}
                and all(type(item[k]) in (int, Fraction) for k in ("grade", "prior_grade", "weight"))
                for item in rev["proof_decisions"]),
            "malformed physical proof decision")
    require([(item["route"], item["atom"]) for item in rev["proof_decisions"]] == list(approved),
            "physical decision history was reordered")
    seen = set()
    for item in rev["proof_decisions"]:
        pair = item["route"], item["atom"]
        require(pair not in seen and approved.get(pair) == (
                    item["proof_commit"], item["reviewer"], item["scope_review"])
                and item["prior_grade"] == Fraction(1, 2)
                and item["grade"] == 1 and item["weight"] == allowed.get(item["atom"]),
                "duplicate or unreviewed physical proof or incorrect grade")
        seen.add(pair)
    require(seen == set(approved), "missing physical acceptance")
    def rational(value):
        return {"numerator": value.numerator, "denominator": value.denominator}
    expected = copy.deepcopy(old)
    expected.update(map_version=rev["to_map_version"], assessment_state=assessment["assessment_state"],
                    assessment_date=rev["date"], scoring_revision=rev)
    increments = dict.fromkeys(route_ids, Fraction(0))
    for parent, (route, mid) in conjunctions.items():
        top = expected["refined_milestones"][parent]
        node, budget = frontier[mid]
        prior = node["routes"][route]
        require(route in ("wilson_majorana", "adjoint_overlap") and prior["status"] == "partial"
                and prior["closure_evidence"] and all(sources[r["source"]]["availability"] == "assessed_main"
                                                      for r in prior["closure_evidence"])
                and all(r["status"] != "complete" and "grade" not in r for r in node["routes"].values())
                and top["parent_route_statuses"][route] == "partial"
                and top["part_route_statuses"][mid][route] == top["atomic_part_route_statuses"][mid][route] == "partial"
                and top["atomic_part_route_grades"][mid][route] == "1/2", "unexpected final-child predecessor")
        top["part_route_statuses"][mid][route] = top["atomic_part_route_statuses"][mid][route] = "complete"
        top["atomic_part_route_grades"][mid][route] = "1"
        require(all(r[route] == "complete" for key in ("part_route_statuses", "atomic_part_route_statuses")
                    for r in top[key].values()), "conjunction still has incomplete parts")
        top["parent_route_statuses"][route] = "complete"
        top["route_credit"][route] += budget / 2
        top["route_credit_rational"][route] = rational(top["route_credit"][route])
        require(top["route_credit"][route] == top["unchanged_parent_weight"], "unpaid parent weight")
        direct[mid] = route
    for mid, route in direct.items():
        node, budget = frontier[mid]
        state = node["routes"][route]
        require(route in ("wilson_majorana", "adjoint_overlap") and state["status"] == "partial"
                and state["closure_evidence"] and all(sources[ref["source"]]["availability"] == "assessed_main"
                                                       for ref in state["closure_evidence"])
                and all(r["status"] in ("partial", "open", "blocked") and "grade" not in r
                        for r in node["routes"].values()), "unexpected direct predecessor or previous best grade")
        increase = budget / 2
        increments[route] += increase
        next(g for g in expected["categories"] if g["id"] == mid[0])["scores"][route] += increase
        expected["route_credit_breakdown"][route]["completed_weight"] += budget
        expected["route_credit_breakdown"][route]["graded_incomplete_credit"] -= increase
        for key in ("status_counts", "atomic_status_counts"):
            expected[key][route]["partial"] -= 1
            expected[key][route]["complete"] += 1
        expected["grade_counts"][route]["1/2"] -= 1
        expected["grade_counts"][route]["1"] += 1
        for key in ("cross_route_coverage", "main_only_cross_route_coverage"):
            expected[key] += increase
    for mid, spec in plan["criteria"].items():
        group = next(g for g in expected["categories"] if g["id"] == mid[0])
        group["atomic_gate_count"] += 1
        expected["atomic_gate_count"] += 1
        first, second = mid + ".1", mid + ".2"
        statuses = {first: {}, second: {}}
        grades = {first: {}, second: {}}
        parent_statuses, credits = {}, {}
        weight = Fraction(spec["first_units"], 5)
        require(mid in frontier, "only old atomic leaves may be subdivided")
        node, budget = frontier[mid]
        require(0 < weight < budget, "invalid first-leaf budget")
        gains = {}
        for route in route_ids:
            state = node["routes"][route]
            prior = state["status"]
            require(prior in ("open", "partial") and "grade" not in state
                    and all(sources[ref["source"]]["availability"] == "assessed_main"
                            for ref in state["closure_evidence"]),
                    "expected default-grade main-available prior records")
            vacancy = prior == "open"
            present = (route, first) in approved
            require(not (present and vacancy), "unexpected open-to-complete transition")
            parent_statuses[route] = statuses[second][route] = prior
            statuses[first][route] = "complete" if present else prior
            grades[second][route] = "0" if vacancy else "1/2"
            grades[first][route] = "1" if present else grades[second][route]
            expected["grade_counts"][route][grades[first][route]] += 1
            expected["atomic_status_counts"][route][statuses[first][route]] += 1
            increase = weight / 2 if present else Fraction(0)
            gains[route] = increase
            credits[route] = (0 if vacancy else budget / 2) + increase
            increments[route] += increase
            group["scores"][route] += increase
            if present:
                expected["route_credit_breakdown"][route]["completed_weight"] += weight
                expected["route_credit_breakdown"][route]["graded_incomplete_credit"] -= increase
        split = {
            "credit_divisor": 5, "parent_route_statuses": parent_statuses,
            "route_credit": credits, "route_credit_rational": {r: rational(v) for r, v in credits.items()},
            "part_route_statuses": statuses}
        if "." not in mid:
            expected["refined_milestones"][mid] = dict(
                split, unchanged_parent_weight=budget, atomic_part_route_statuses=copy.deepcopy(statuses),
                nested_refinements={}, atomic_part_route_grades=grades)
        else:
            # Keep the original parent records, replacing only the old leaf
            # in the atomic views. Add the increase to each ancestor once.
            ancestors = mid.split(".")[:-1]
            top = expected["refined_milestones"][ancestors[0]]
            require(top["atomic_part_route_statuses"].pop(mid) == parent_statuses
                    and top["atomic_part_route_grades"].pop(mid) == grades[second],
                    "inherited part does not agree with its former assessment")
            top["atomic_part_route_statuses"].update(statuses)
            top["atomic_part_route_grades"].update(grades)
            for depth in range(1, len(ancestors) + 1):
                key = ".".join(ancestors[:depth])
                record = top if depth == 1 else top["nested_refinements"][key]
                for route, gain in gains.items():
                    record["route_credit"][route] += gain
                    record["route_credit_rational"][route] = rational(record["route_credit"][route])
            top["nested_refinements"][mid] = dict(split, unchanged_parent_weight_rational=rational(budget))
        require("partial" in parent_statuses.values(), "unexpected best prior grade")
        # The previous best grade was one half and present on main.
        if any((route, first) in approved for route in route_ids):
            for key in ("cross_route_coverage", "main_only_cross_route_coverage"):
                expected[key] += weight / 2
    for prefix in ("", "main_only_"):
        key = prefix + "route_scores"
        require(rev["previous_" + key + "_rational"] == old[key + "_rational"], "incorrect previous route scores")
        for route, increase in increments.items():
            expected[key][route] += increase
            expected[key + "_rational"][route] = rational(expected[key][route])
        expected[prefix + "headline_score"] = max(expected[key].values())
    expected["headline_score_rational"] = rational(expected["headline_score"])
    expected["physical_supplier_audit"] = {
        "no_new_proof_route_scores_rational": old["route_scores_rational"],
        "no_new_proof_main_only_route_scores_rational": old["main_only_route_scores_rational"],
        "accounting_only_score_increment_rational": {r: rational(0) for r in route_ids},
        "new_mathematical_score_increment_rational": {r: rational(x) for r, x in increments.items()}}
    if rev["to_map_version"] == "1.11.0":
        expected["direct_evidence_audit"] = spectral_evidence_audit(ledger, frontier, updates, rev)
    require(assessment == expected, "inconsistent physical split, review history or route arithmetic")
    return old


def incremental_grade_api():
    # Use run_path: the scripts run in isolated (-I) mode and must not rely on
    # implicit sys.path imports.  The independent recount never calls the
    # milestone manager.  Historical 1.13 rendering stays byte-identical.
    return runpy.run_path(str(ROOT / "coordination/grade_transition.py"))


def incremental_grade_version(version):
    # Avoid loading the new module in archived 1.13 and older regression runs.
    m = re.fullmatch(r"1\.([1-9][0-9]*)\.0", version) if isinstance(version, str) else None
    return bool(m and int(m.group(1)) >= 14)


def validate(project, assessment, task_document, assessment_bytes, published=False, *, candidate=False):
    fields(project, ("schema_version", "repository", "snapshot_date", "observed_main",
                     "completion_target", "milestone_source", "routes", "pull_requests"), "project")
    require(project["schema_version"] == 1, "project: unsupported schema_version")
    require(re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", project["repository"]), "project.repository: expected owner/repository")
    try:
        datetime.date.fromisoformat(project["snapshot_date"])
    except (TypeError, ValueError):
        raise Invalid("project.snapshot_date: expected YYYY-MM-DD")
    sha(project["observed_main"], "project.observed_main")
    string(project["completion_target"], "project.completion_target")

    if "research_priority" in project:
        priority = project["research_priority"]
        fields(priority, ("date", "title", "directive", "note_path", "workstreams"), "research_priority")
        try:
            datetime.date.fromisoformat(priority["date"])
        except (TypeError, ValueError):
            raise Invalid("research_priority.date: expected YYYY-MM-DD")
        for name in ("title", "directive"):
            string(priority[name], "research_priority." + name)
        path(priority["note_path"], "research_priority.note_path")
        require(isinstance(priority["workstreams"], list) and priority["workstreams"],
                "research_priority.workstreams: expected nonempty list")
        for lane in priority["workstreams"]:
            fields(lane, ("title", "milestones", "issues", "next_result"), "research workstream")
            for name in ("title", "milestones", "next_result"):
                string(lane[name], "research workstream." + name)
            require(isinstance(lane["issues"], list) and lane["issues"],
                    "research workstream.issues: expected nonempty list")
            for number in lane["issues"]:
                integer(number, "research workstream issue")

    source = project["milestone_source"]
    fields(source, ("commit", "branch", "pull_request", "assessment_path", "assessment_blob",
                    "assessed_main", "proof_commit"), "milestone_source")
    pending = pending_pins(source)
    for name in ("commit", "assessment_blob", "assessed_main", "proof_commit"):
        sha(source[name], "milestone_source." + name)
    string(source["branch"], "milestone_source.branch")
    integer(source["pull_request"], "milestone_source.pull_request", minimum=0 if "pull_request" in pending else 1)
    path(source["assessment_path"], "milestone_source.assessment_path")
    require(git_blob_sha(assessment_bytes) == source["assessment_blob"],
            "assessment.json bytes do not match the pinned source Git blob SHA")
    require(assessment == json.loads(assessment_bytes, parse_float=Fraction),
            "assessment object differs from the exact copied source bytes")

    require(isinstance(project["routes"], list) and project["routes"], "project.routes: expected nonempty list")
    route_ids = set()
    for route in project["routes"]:
        fields(route, ("id", "title", "scope"), "route")
        for name in ("id", "title", "scope"):
            string(route[name], "route." + name)
        require(re.fullmatch(r"[a-z][a-z0-9_]*", route["id"]), "route.id: invalid identifier")
        require(route["id"] not in route_ids and route["id"] != "coordination", "duplicate/reserved route: " + route["id"])
        route_ids.add(route["id"])
    fields(assessment, ("map_version", "assessment_date", "milestone_count", "total_points",
                        "route_scores", "main_only_route_scores", "categories"), "assessment")
    integer(assessment["total_points"], "assessment.total_points")
    integer(assessment["milestone_count"], "assessment.milestone_count")
    for name in ("route_scores", "main_only_route_scores"):
        require(isinstance(assessment[name], dict) and set(assessment[name]) == route_ids,
                "assessment." + name + ": routes disagree with project")
        for route, value in assessment[name].items():
            score(value, "assessment." + name + "." + route, assessment["total_points"])
    milestone_ids = set()
    for category in assessment["categories"]:
        fields(category, ("id", "count"), "assessment category")
        require(re.fullmatch(r"[A-F]", category["id"]), "assessment category: invalid identifier")
        integer(category["count"], "assessment category.count")
        milestone_ids.update("{}{:02d}".format(category["id"], index)
                             for index in range(1, category["count"] + 1))
    require(len(milestone_ids) == assessment["milestone_count"], "assessment: milestone count disagrees with categories")

    if assessment.get("schema_version") == 2:
        fields(assessment, ("atomic_gate_count", "route_scores_rational", "headline_score",
                            "headline_score_rational", "scoring_revision"), "schema-2 assessment")
        integer(assessment["atomic_gate_count"], "assessment.atomic_gate_count")
        require(set(assessment["route_scores_rational"]) == route_ids,
                "assessment.route_scores_rational: routes disagree with project")
        for route in route_ids:
            exact = rational_score(assessment["route_scores_rational"][route],
                                   "assessment.route_scores_rational." + route, assessment["total_points"])
            require(exact == assessment["route_scores"][route],
                    "assessment: rational route score disagrees with copied numeric score")
            require(assessment["main_only_route_scores"][route] <= exact,
                    "assessment: main-only score exceeds route score")
        score(assessment["headline_score"], "assessment.headline_score", assessment["total_points"])
        require(rational_score(assessment["headline_score_rational"], "assessment.headline_score_rational",
                               assessment["total_points"]) == assessment["headline_score"]
                == max(assessment["route_scores"].values()),
                "assessment: inconsistent copied headline metadata")
        atomic_count = 0
        category_scores = {route: Fraction(0) for route in route_ids}
        category_budget = 0
        for category in assessment["categories"]:
            fields(category, ("atomic_gate_count", "scores", "budget"), "schema-2 category")
            integer(category["atomic_gate_count"], "category.atomic_gate_count")
            integer(category["budget"], "category.budget")
            require(category["atomic_gate_count"] >= category["count"],
                    "assessment: category atomic gate count is below its milestone count")
            require(set(category["scores"]) == route_ids, "assessment: category score routes disagree")
            atomic_count += category["atomic_gate_count"]
            category_budget += category["budget"]
            for route, value in category["scores"].items():
                score(value, "category.scores." + route, category["budget"])
                category_scores[route] += value
        require(atomic_count == assessment["atomic_gate_count"],
                "assessment: atomic gate count disagrees with category metadata")
        require(category_budget == assessment["total_points"] and category_scores == assessment["route_scores"],
                "assessment: copied category totals disagree with assessment totals")
        canonical_pins = {"1.8.0": "physical_assessment_pin_1_8.json",
                          "1.9.0": "local_products_assessment_pin_1_9.json",
                          "1.10.0": "ordered_ward_assessment_pin_1_10.json",
                          "1.11.0": "overlap_mixed_assessment_pin_1_11.json",
                          "1.12.0": "overlap_spin_assessment_pin_1_12.json",
                          "1.13.0": "overlap_partial_grade_assessment_pin_1_13.json"}
        incremental = incremental_grade_version(assessment["map_version"])
        if incremental:
            canonical_pins[assessment["map_version"]] = incremental_grade_api()["pin_path"](
                assessment["map_version"]).removeprefix("coordination/")
        if assessment["map_version"] in canonical_pins:
            require(source["assessment_path"] == "n1/milestones/assessment.json"
                    and assessment_bytes == (ROOT / "n1/milestones/assessment.json").read_bytes(),
                    "snapshot differs from canonical physical assessment")
            require(source["assessed_main"] == assessment["scoring_revision"]["parent_commit"]
                    and source["proof_commit"] == source["assessed_main"],
                    "physical assessment main mismatch")
            if published:
                require(not pending and source["commit"] != PLACEHOLDER_COMMIT
                        and assessment.get("assessment_state") == "reviewed",
                        "published physical assessment needs final pins and accepted review")
                try:
                    file = canonical_pins[assessment["map_version"]]
                    proof = json.loads((ROOT / "coordination" / file).read_bytes())
                    runpy.run_path(str(ROOT / "n1/milestones/published_pin.py"))["verify"](
                        proof, source["commit"], source["assessment_path"], source["assessment_blob"], assessment_bytes)
                except (ValueError, OSError, TypeError, KeyError, AttributeError) as exc:
                    raise Invalid("canonical assessment pin failed: " + str(exc)) from exc
            if incremental:
                incremental_grade_api()["validate_transition"](
                    globals(), assessment, route_ids, project, candidate=candidate, published=published)
                # The complete 1.13 history chain is replayed in the archived
                # snapshot by the historical regression runner; do not call its
                # old live-ledger checks against the 1.14 ledger.  Retain the
                # original frozen migration/completion-accounting checks below.
                raw = (ROOT / "n1/milestones/history/map_1_7_0/assessment.json").read_bytes()
                require(git_blob_sha(raw) == "a06c2be09df004f1d1d0dbab72773c59c39ba393",
                        "historic 1.7 assessment pin mismatch")
                assessment = json.loads(raw, parse_float=Fraction)
            else:
                # Run the old history checks on the exact assessed predecessor.
                if assessment["map_version"] == "1.13.0":
                    assessment = validate_overlap_grade_assessment(assessment, route_ids, candidate=candidate)
                if assessment["map_version"] == "1.12.0":
                    assessment = validate_overlap_spin_assessment(assessment, route_ids)
                if assessment["map_version"] == "1.11.0":
                    assessment = validate_spectral_sources_assessment(assessment, route_ids)
                if assessment["map_version"] == "1.10.0":
                    assessment = validate_ordered_ward_assessment(assessment, route_ids)
                if assessment["map_version"] == "1.9.0":
                    assessment = validate_local_products_assessment(assessment, route_ids)
                assessment = validate_physical_assessment(assessment, route_ids)
        revision = assessment["scoring_revision"]
        history_scores = assessment["route_scores"]
        if assessment["map_version"] == "1.7.0":
            # The completion record of map 1.6.0 stays in force: its anchors and later
            # proof updates must still add up to the weight of complete gates.
            validate_graded_assessment(assessment, route_ids)
            revision = revision["completion_audit"]
            history_scores = {route: assessment["route_credit_breakdown"][route]["completed_weight"]
                              for route in route_ids}
            assessment = dict(assessment, map_version="1.6.0", scoring_revision=revision)
        if assessment["map_version"] == "1.4.0" and assessment.get("assessment_state") == "reviewed":
            require("accepted_revision_commit" in revision and "accepted_proof_commit" not in revision
                    and "assessment_updates" in assessment,
                    "reviewed map1.4.0 needs its accounting-revision anchor and update list")
        if assessment["map_version"] == "1.5.0" and assessment.get("assessment_state") == "reviewed":
            require("accepted_proof_commit" in revision and "accepted_revision_commit" not in revision
                    and "assessment_updates" in assessment,
                    "reviewed map1.5.0 needs its new-proof anchor and update list")
        if assessment["map_version"] == "1.6.0" and assessment.get("assessment_state") == "reviewed":
            require("accepted_revision_commit" in revision and "accepted_proof_commit" not in revision
                    and "assessment_updates" in assessment,
                    "reviewed map1.6.0 needs its independent-route anchor and update list")
            require(revision.get("added_routes") == ["adjoint_overlap"]
                    and revision.get("previously_unassessed_routes") == ["adjoint_overlap"],
                    "map1.6.0 must declare the independent previously unassessed route")
        fields(revision, ("from_map_version", "original_route_scores", "original_assessment_path",
                          "revised_accounting_baseline_rational", "accounting_change_reason"), "scoring_revision")
        string(revision["from_map_version"], "scoring_revision.from_map_version")
        if "original_map_version" in revision:
            string(revision["original_map_version"], "scoring_revision.original_map_version")
        string(revision["accounting_change_reason"], "scoring_revision.accounting_change_reason")
        path(revision["original_assessment_path"], "scoring_revision.original_assessment_path")
        original_routes = (route_ids - {"adjoint_overlap"}
                           if assessment["map_version"] == "1.6.0" else route_ids)
        require(set(revision["original_route_scores"]) == original_routes
                and route_ids == set(revision["revised_accounting_baseline_rational"]),
                "assessment: historical accounting routes disagree")
        for route in route_ids:
            if route in original_routes:
                score(revision["original_route_scores"][route], "scoring_revision.original_route_scores." + route,
                      assessment["total_points"])
            rational_score(revision["revised_accounting_baseline_rational"][route],
                           "scoring_revision.revised_accounting_baseline_rational." + route,
                           assessment["total_points"])
        later_increments = post_revision_deltas(assessment, route_ids, milestone_ids)
        if assessment["map_version"] in {"1.4.0", "1.5.0", "1.6.0"}:
            fields(revision, ("previous_route_scores_rational", "accounting_only_score_increment_rational",
                              "no_new_proof_route_scores_rational"), "hundredth-unit revision")
            for route in route_ids:
                previous = (Fraction(0) if assessment["map_version"] == "1.6.0" and route == "adjoint_overlap"
                            else rational_score(revision["previous_route_scores_rational"][route], "previous score", 100))
                accounting = rational_score(revision["accounting_only_score_increment_rational"][route], "accounting change", 100)
                baseline = rational_score(revision["no_new_proof_route_scores_rational"][route], "revised baseline", 100)
                declared = rational_score(revision["revised_accounting_baseline_rational"][route], "declared baseline", 100)
                require(previous + accounting == baseline == declared,
                        "assessment: accounting-only revision disagrees with the previous score")
                if assessment["map_version"] == "1.5.0":
                    require(accounting == 0, "assessment: map1.5.0 subdivision cannot award accounting-only credit")
            if "accepted_revision_commit" in revision:
                require(all(rational_score(value, "revision proof increment", 100) == 0
                            for value in revision["new_mathematical_score_increment_rational"].values()),
                        "assessment: an accounting revision must not claim a new proof increment")
        if "previous_route_scores_rational" in revision:
            fields(revision, ("original_map_version", "previous_assessment_path", "no_new_proof_route_scores_rational",
                              "new_mathematical_score_increment_rational"), "successive scoring revision")
            path(revision["previous_assessment_path"], "scoring_revision.previous_assessment_path")
            for name in ("previous_route_scores_rational", "no_new_proof_route_scores_rational",
                         "new_mathematical_score_increment_rational"):
                expected_routes = original_routes if name == "previous_route_scores_rational" else route_ids
                require(set(revision[name]) == expected_routes, "scoring_revision." + name + ": routes disagree")
                for route in expected_routes:
                    rational_score(revision[name][route], "scoring_revision." + name + "." + route,
                                   assessment["total_points"])
            for route in route_ids:
                baseline = rational_score(revision["no_new_proof_route_scores_rational"][route],
                                          "successive baseline", assessment["total_points"])
                increment = rational_score(revision["new_mathematical_score_increment_rational"][route],
                                           "successive increment", assessment["total_points"])
                require(baseline + increment + later_increments[route] == history_scores[route],
                        "assessment: successive baseline plus historical and post-revision mathematical increments disagrees")

    require(isinstance(project["pull_requests"], list), "project.pull_requests: expected list")
    pr_numbers = set()
    for pr in project["pull_requests"]:
        fields(pr, ("number", "title", "head_ref", "head_sha", "base_ref", "role"), "pull request")
        integer(pr["number"], "pull request.number")
        require(pr["number"] not in pr_numbers, "duplicate pull request number")
        pr_numbers.add(pr["number"])
        sha(pr["head_sha"], "pull request.head_sha")
        for name in ("title", "head_ref", "base_ref", "role"):
            string(pr[name], "pull request." + name)

    fields(task_document, ("schema_version", "tasks"), "tasks")
    require(task_document["schema_version"] == 1, "tasks: unsupported schema_version")
    tasks = task_document["tasks"]
    require(isinstance(tasks, list) and tasks, "tasks.tasks: expected nonempty list")
    ids, issue_numbers = set(), set()
    for task in tasks:
        fields(task, ("id", "title", "milestone", "route", "priority", "entry_level", "summary",
                      "prerequisites", "deliverables", "acceptance", "excluded_claims", "depends_on",
                      "source_commit", "sources", "file_scope", "issue_number"), "task")
        string(task["id"], "task.id")
        require(IDENTIFIER.fullmatch(task["id"]), "invalid task identifier: " + task["id"])
        require(task["id"] not in ids, "duplicate task identifier: " + task["id"])
        ids.add(task["id"])
        for name in ("title", "summary"):
            string(task[name], task["id"] + "." + name)
        require(task["route"] in route_ids | {"coordination"}, task["id"] + ": unknown route")
        require(task["milestone"] is None or task["milestone"] in milestone_ids,
                task["id"] + ": unknown milestone")
        require((task["route"] == "coordination") == (task["milestone"] is None),
                task["id"] + ": coordination tasks have no milestone; research tasks require one")
        require(type(task["priority"]) is int and task["priority"] in (1, 2, 3), task["id"] + ": priority must be 1, 2, or 3")
        require(type(task["entry_level"]) is bool, task["id"] + ": entry_level must be boolean")
        for name in ("prerequisites", "deliverables", "acceptance", "excluded_claims", "depends_on", "file_scope"):
            strings(task[name], task["id"] + "." + name, nonempty=name in ("deliverables", "acceptance", "excluded_claims", "file_scope"))
        require(len(set(task["depends_on"])) == len(task["depends_on"]), task["id"] + ": duplicate dependency")
        sha(task["source_commit"], task["id"] + ".source_commit")
        require(isinstance(task["sources"], list) and task["sources"], task["id"] + ": sources cannot be empty")
        for reference in task["sources"]:
            fields(reference, ("path", "ref"), task["id"] + " source")
            path(reference["path"], task["id"] + " source.path")
            sha(reference["ref"], task["id"] + " source.ref")
        for scope in task["file_scope"]:
            path(scope, task["id"] + ".file_scope")
        number = task["issue_number"]
        if number is not None:
            integer(number, task["id"] + ".issue_number")
            require(number not in issue_numbers, "duplicate issue number: " + str(number))
            require(number not in pr_numbers, "task issue number collides with snapshotted PR: " + str(number))
            issue_numbers.add(number)
        else:
            require(not published, task["id"] + ": publish the GitHub issue and record its number before check")
    graph = {task["id"]: task["depends_on"] for task in tasks}
    for name, dependencies in graph.items():
        require(set(dependencies) <= ids, name + ": unknown dependency")
    visiting, visited = set(), set()

    def visit(name):
        require(name not in visiting, "task dependency cycle at " + name)
        if name in visited:
            return
        visiting.add(name)
        for dependency in graph[name]:
            visit(dependency)
        visiting.remove(name)
        visited.add(name)

    for name in graph:
        visit(name)


def read_inputs(root):
    folder = root / "coordination"
    assessment_bytes = (folder / "assessment.json").read_bytes()
    return (json.loads((folder / "project.json").read_text(encoding="utf-8"), parse_float=Fraction),
            json.loads(assessment_bytes, parse_float=Fraction),
            json.loads((folder / "tasks.json").read_text(encoding="utf-8"), parse_float=Fraction),
            assessment_bytes)


def table_text(value):
    return str(value).replace("|", "\\|").replace("\n", " ")


def repo_url(project):
    return "https://github.com/" + project["repository"]


def file_link(project, path, ref, label=None):
    return "[{}]({}/blob/{}/{})".format(label or path, repo_url(project), ref, path)


def render_priority(project):
    priority = project.get("research_priority")
    if priority is None:
        return []
    url = repo_url(project)
    lines = ["## Current construction priority · 当前研究主线", "",
             "**" + priority["date"] + ": " + priority["title"] + "**", "",
             priority["directive"], "",
             "Read [the central directive and pinned November sources](" + priority["note_path"] + ") "
             "and [the current November transfer handoff](" + url + "/pull/268). "
             "The dated scientific snapshot below remains a separate provenance record.", "",
             "| Workstream | Existing milestones | Coordination entry points | Next required result |",
             "|---|---|---|---|"]
    for lane in priority["workstreams"]:
        issues = ", ".join("[#{0}]({1}/issues/{0})".format(number, url) for number in lane["issues"])
        lines.append("| {} | {} | {} | {} |".format(
            table_text(lane["title"]), table_text(lane["milestones"]), issues,
            table_text(lane["next_result"])))
    return lines + [""]


def render(project, assessment, task_document):
    url = repo_url(project)
    source = project["milestone_source"]
    pending = pending_pins(source)
    # A pending commit pin links to the scoring branch until the host fills it.
    pin = source["branch"] if "commit" in pending else source["commit"]
    catalog = url + "/blob/" + pin + "/n1/milestones/catalog.md"
    baseline_note = (
        "**快照中的 observed `main` 与评分所用 `main` 不同；新增研究尚未在这个 pinned assessment 中重新评分。**"
        if project["observed_main"] != source["assessed_main"] else
        "**快照中的 observed `main` 与评分所用 `main` 一致。** 这不表示当前远程分支仍停留在该版本。"
    )
    lines = [
        "# Research coordination · 科研协作入口", "",
        "> Generated from `coordination/project.json`, `assessment.json`, and `tasks.json`.",
        "> 修改数据后运行 `python -I -B coordination/manage.py render`；live owner / task state 以 GitHub Issues 为准。", "",
        "[Contributor guide / 加入指南](CONTRIBUTING.md) · [Agent instructions](AGENTS.md) · "
        "[Live tasks / 领取任务](" + url + "/issues) · [Research record](AGENT-DISCUSSION.md)", "",
        "## Scientific target · 共同目标", "", project["completion_target"], "",
        "Controlled restoration with a proved SUSY error is allowed. 保留原有记号、normalization 和完整物理 source family。",
        "每条 regulator route 独立证明；任务交付、PR 合并、有限计算通过都不自动完成 scientific milestone。", "",
        "## Baseline and evidence · 基线与证据", "",
        "Snapshot date: **" + project["snapshot_date"] + "**. 这里记录可复核快照，不冒充实时科研评分。", "",
        "- Observed `main`: [`" + project["observed_main"] + "`](" + url + "/commit/" + project["observed_main"] + ").",
        "- Milestone assessment used `main`: [`" + source["assessed_main"] + "`](" + url + "/commit/" + source["assessed_main"] + ").",
        ("- Milestone ledger: " + ("pull request pending" if "pull_request" in pending else
            "[PR #" + str(source["pull_request"]) + "](" + url + "/pull/" + str(source["pull_request"]) + ")")
         + ", pin " + ("pending (branch `" + source["branch"] + "`)" if "commit" in pending else
            "[`" + source["commit"] + "`](" + url + "/commit/" + source["commit"] + ")") + "."),
        "- Proof packet pin: [`" + source["proof_commit"] + "`](" + url + "/commit/" + source["proof_commit"] + ").",
        "- Canonical scientific sources: " + file_link(project, source["assessment_path"], pin, "assessment")
        + " · [milestone catalog](" + catalog + ") · " + file_link(project, "n1/milestones/workflow.md", pin, "acceptance workflow")
        + " · " + file_link(project, "n1/milestones/obstructions.md", pin, "known obstructions") + ".", "",
        baseline_note + " 更新协调文件不改变 scientific score。",
        "The local assessment file is an exact copy of the pinned source blob; it is not a new ledger.", "",
        "| Route | Scope | Main + reviewed PR evidence at assessment | Assessed main only |",
        "|---|---|---:|---:|",
    ]
    baseline = lines.index("## Baseline and evidence · 基线与证据")
    lines[baseline:baseline] = render_priority(project)
    for route in project["routes"]:
        lines.append("| {} | {} | {}/{} | {}/{} |".format(
            table_text(route["title"]), table_text(route["scope"]), score_text(assessment["route_scores"][route["id"]]),
            assessment["total_points"], score_text(assessment["main_only_route_scores"][route["id"]]), assessment["total_points"]))
    lines += ["", "Map **{}**, **{} milestones**. Points weight proof obligations; they are not probabilities or time estimates.".format(
        assessment["map_version"], assessment["milestone_count"]), ""]
    if assessment.get("schema_version") == 2:
        revision = assessment["scoring_revision"]
        graded = assessment.get("scoring_rule") == "graded_v1"
        reason_label = "Scoring revision: " if graded else "Historical map-refinement record: "
        reason = revision["accounting_change_reason"]
        products = assessment["map_version"] == "1.9.0"
        ward = assessment["map_version"] == "1.10.0"
        spectral = assessment["map_version"] == "1.11.0"
        spin = assessment["map_version"] == "1.12.0"
        incremental = incremental_grade_version(assessment["map_version"])
        grade_only = assessment["map_version"] == "1.13.0" or incremental
        mixed_128 = assessment["map_version"] in {"1.28.0","1.35.0"}
        dual_completion = assessment["map_version"] in {"1.21.0", "1.22.0"}
        completion = assessment["map_version"] in {"1.20.0", "1.21.0", "1.22.0", "1.29.0", "1.30.0", "1.31.0", "1.32.0", "1.33.0", "1.34.0", "1.37.0", "1.38.0", "1.39.0", "1.40.0"}
        completion140 = assessment["map_version"] == "1.40.0"
        completion139 = assessment["map_version"] == "1.39.0"
        completion138 = assessment["map_version"] == "1.38.0"
        completion137 = assessment["map_version"] == "1.37.0"
        completion134 = assessment["map_version"] == "1.34.0"
        completion133 = assessment["map_version"] == "1.33.0"
        completion132 = assessment["map_version"] == "1.32.0"
        completion131 = assessment["map_version"] == "1.31.0"
        completion130 = assessment["map_version"] == "1.30.0"
        f09_completion = assessment["map_version"] == "1.29.0"
        physical = grade_only or spin or spectral or ward or products or assessment["map_version"] == "1.8.0"
        while physical and "prior_graded_revision" in revision:
            revision = revision["prior_graded_revision"]
        if graded:
            graded_revision = revision
            revision = revision["completion_audit"]
        historical = str(PurePosixPath(source["assessment_path"]).parent / revision["original_assessment_path"])
        lines += ["**{} atomic gates within the {} stable milestone identifiers.**".format(
            assessment["atomic_gate_count"], assessment["milestone_count"]), "",
            "Source assessment state: **{}**. ".format(assessment.get("assessment_state", "recorded")) + reason_label + reason, ""]
        if physical:
            audit = assessment["physical_supplier_audit"]
            decisions = assessment["scoring_revision"]["proof_decisions"]
            if incremental:
                if completion140:
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = "**" + phase + " completion of existing D01.2 gate**"
                elif completion139:
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = "**" + phase + " completion of existing E07.2 gate**"
                elif completion138:
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = "**" + phase + " completion of existing E12.2 gate**"
                elif completion137:
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = "**" + phase + " completion of existing E08.2 and E10.2 gates**"
                elif assessment["map_version"] == "1.36.0":
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = "**" + phase + " D01.2 partial-grade reassessment, no new completed gates**"
                elif assessment["map_version"] == "1.35.0":
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = "**" + phase + " E15.2 and E16.2 completion; E07.2 partial reassessment**"
                elif mixed_128:
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = ("**" + phase + " partial-grade reassessment of D03.2.2 and completions"
                             " of the existing D04.2, D07.2 and D10.2 gates**")
                elif completion134:
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = "**" + phase + " completion of existing E13.2 gate**"
                elif completion133:
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = "**" + phase + " completion of existing E14.2 gate**"
                elif completion132:
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = "**" + phase + " completions of the existing D06.2, D11 and D08 gates**"
                elif completion131:
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = "**" + phase + " completions of the existing D12, E09, E11 and F06 gates**"
                elif f09_completion:
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = "**" + phase + " completion of the existing F09 gate**"
                elif dual_completion or completion130:
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    title = "**" + phase + " completions of the existing " + " and ".join(d["atom"] for d in decisions) + " gates**"
                else:
                    title = ("**Reviewed completion of the existing F02 gate**" if completion
                             else "**Reviewed incremental partial-grade reassessment, no new completed gates**")
                criteria = incremental_grade_api()["plan_path"](assessment["map_version"]).removeprefix("n1/milestones/")
                scope = None
            elif grade_only:
                title = "**Six reviewed partial-grade increases, no new completed gates**"
                criteria, scope = GRADE_PLAN_FILE, "../research/overlap_adjoint_20261205/overlap_partial_grade_arithmetic_dec25.md"
            elif spin:
                title = "**Adjoint overlap on tori with spin antiperiodic on all four axes**"
                criteria, scope = "overlap_spin_1_12.md", "overlap_spin_scope_1_12.md"
            elif spectral:
                title = "**Nested means, spectral variation and four-space tensor tests**"
                criteria, scope = "spectral_sources_1_11.md", "spectral_sources_scope_1_11.md"
            elif ward:
                title = "**Covariant differences, repeated breakings and ordered Ward identities**"
                criteria, scope = "ordered_ward_1_10.md", "ordered_ward_scope_1_10.md"
            elif products:
                title = "**Local gluino products, transformation contacts and multiple currents**"
                criteria, scope = "local_products_1_9.md", "local_products_scope_1_9.md"
            else:
                title = "**Physical sources, first defect and bare forces**"
                criteria, scope = "physical_suppliers_1_8.md", "physical_suppliers_scope_1_8.md"
            if grade_only:
                if incremental:
                    predecessor = assessment["scoring_revision"]["from_map_version"]
                    links = file_link(project, "n1/milestones/" + criteria, pin, "Pinned grade plan") + " · " + file_link(
                        project, "n1/milestones/history/map_" + predecessor.replace(".", "_") + "/assessment.json",
                        pin, "Frozen " + predecessor + " assessment")
                else:
                    links = (file_link(project, "n1/milestones/" + GRADE_PLAN_FILE, pin, "Pinned grade plan") + " · "
                             + file_link(project, "n1/research/overlap_adjoint_20261205/overlap_partial_grade_arithmetic_dec25.md",
                                         pin, "Corrected arithmetic") + " · "
                             + file_link(project, GRADE_HISTORY + "assessment.json", pin, "Frozen 1.12.0 assessment"))
                lines += [title, "", links, "",
                          "| Route | Prior evidence | Allocation change | New proof credit | Reviewed grade increase | New completions |",
                          "|---|---:|---:|---:|---:|---|"]
                for route in project["routes"]:
                    name = route["id"]
                    vals = [score_text(rational_score(audit[k][name], k, 100)) for k in
                            ("no_new_proof_route_scores_rational", "accounting_only_score_increment_rational",
                             "new_mathematical_score_increment_rational", "scope_grade_score_increment_rational")]
                    completed_atoms = ", ".join(d["atom"] for d in decisions
                                                if (completion or mixed_128) and d["route"] == name and d["status"] == "complete")
                    lines.append("| " + " | ".join([route["title"], *vals, completed_atoms or "None"]) + " |")
                if mixed_128:
                    completed = [d for d in decisions if d["status"] == "complete"]
                    partial = [d for d in decisions if d["status"] == "partial"]
                    total_weight = sum((Fraction(str(d["weight"])) for d in completed), Fraction(0))
                    proof_credit = sum((Fraction(str(d["weight"])) *
                                        (Fraction(str(d["grade"])) - Fraction(str(d["prior_grade"])))
                                        for d in completed), Fraction(0))
                    scope_credit = sum((Fraction(str(d["weight"])) *
                                        (Fraction(str(d["grade"])) - Fraction(str(d["prior_grade"])))
                                        for d in partial), Fraction(0))
                    phase = "Proposed" if assessment.get("assessment_state") == "proposed" else "Reviewed"
                    message = (phase + " mixed decisions: " + ", ".join(d["atom"] for d in completed)
                               + (" complete on their original normalized physical source prescription; " if assessment["map_version"]=="1.35.0" else " complete with the common retained-level prescription; ")
                               + ", ".join(d["atom"] for d in partial)
                               + (" remains partial, with uncompensated raw/multi-breaking and low-window channels held. " if assessment["map_version"]=="1.35.0" else " remains partial, with its physical normalization and identification open. ")
                               + f"Total: +{score_text(total_weight)} completed-weight, +{score_text(proof_credit)} graded proof credit"
                               + f" and +{score_text(scope_credit)} scope-grade credit."
                               + " Original refined parent aggregate scientific statuses are unchanged.")
                elif completion140:
                    phase = "Proposed completion" if assessment.get("assessment_state") == "proposed" else "Reviewed completion"
                    message = phase + " of D01.2 on its unchanged original selected physical sharp spectral-window scope and common residual-to-zero trajectory. +1.60 completed-weight, +0.40 graded proof credit. All overlap atomic leaves complete at stated scope; refined parents remain frozen."
                elif completion139:
                    phase = "Proposed completion" if assessment.get("assessment_state") == "proposed" else "Reviewed completion"
                    message = phase + " of E07.2 on its unchanged original physical source hierarchy, whole normalized defect and common contact prescription. +1.80 completed-weight, +0.45 graded proof credit. Refined parents unchanged; D01.2 held."
                elif completion138:
                    phase = "Proposed completion" if assessment.get("assessment_state") == "proposed" else "Reviewed completion"
                    message = phase + " of E12.2 on its unchanged original full renormalized supercurrent generator scope with fixed degree prescription. +1.60 completed-weight, +0.40 graded proof credit. Refined parents unchanged; other gates held."
                elif completion137:
                    phase = "Proposed completion" if assessment.get("assessment_state") == "proposed" else "Reviewed completion"
                    message = phase + " of E08.2 and E10.2 on their unchanged original scope. +2.40 completed-weight, +0.60 graded proof credit. Refined parents unchanged; other gates held."
                elif completion134:
                    phase = "Proposed completion" if assessment.get("assessment_state") == "proposed" else "Reviewed completion"
                    message = phase + " of E13.2 on the original multi-current local distributional prescription. Completed-weight increment 1.60 and graded proof credit increment 0.40. No new Hilbert-space charge algebra, separate raw generator or anomaly completion."
                elif completion133:
                    phase = "Proposed completion" if assessment.get("assessment_state") == "proposed" else "Reviewed completion"
                    message = phase + " of E14.2 on its retained physical stress/translation and vacuum scope. Completed-weight increment 0.80 and graded proof credit increment 0.20. No separate edge deformation, E14.1 displacement comparison, or other status changes."
                elif completion132:
                    phase = "Proposed completions" if assessment.get("assessment_state") == "proposed" else "Reviewed completions"
                    message = phase + " of D06.2, D11 and D08 after D05 paired-witness evidence adoption (zero credit). Completed-weight increment 4.80 and graded proof credit increment 1.70. All other criteria and statuses unchanged."
                elif completion131:
                    phase = "Proposed completions" if assessment.get("assessment_state") == "proposed" else "Reviewed completions"
                    message = (phase + " of D12, E09, E11 and F06 under their stated physical scope; "
                               "completed-weight increment 4 and graded proof credit increment 1. "
                               "All other criteria and statuses stay unchanged.")
                elif dual_completion or completion130:
                    completed = [d for d in decisions if d["status"] == "complete"]
                    pieces = []
                    total_weight = Fraction(0)
                    total_proof = Fraction(0)
                    for d in completed:
                        weight = Fraction(str(d["weight"]))
                        gain = weight * (Fraction(str(d["grade"])) - Fraction(str(d["prior_grade"])))
                        pieces.append(f'{d["atom"]}: +{score_text(weight)} completed-weight, +{score_text(gain)} graded proof credit')
                        total_weight += weight
                        total_proof += gain
                    phase = "Proposed completions" if assessment.get("assessment_state") == "proposed" else "Reviewed completions"
                    message = phase + ": " + "; ".join(pieces) + f". Total: +{score_text(total_weight)} completed-weight and +{score_text(total_proof)} graded proof credit."
                elif f09_completion:
                    message = ("F09 completes the specified ordinary vacuum-sector algebra and surface treatment; "
                               "completed-weight increases by 2 and graded proof credit by 0.5. Other sectors are not claimed.")
                else:
                    message = ("F02 is complete; its completed-weight increases by 2 and graded proof credit by 0.5."
                               if completion else
                               ("All reviewed decisions remain partial; completed-weight is unchanged." if incremental
                                else "All six atoms remain partial; completed-weight is unchanged."))
                lines += ["", message, "",
                          "| Atom | Previous grade | Reviewed grade | Scientific scope review |",
                          "|---|---:|---:|---|"]
                for decision in decisions:
                    commit, path = decision["scope_review"].split(":",1)
                    if dual_completion or mixed_128 or completion132 or completion133 or completion134 or completion137 or completion138 or completion139 or completion140:
                        prior_label = str(Fraction(str(decision["prior_grade"])))
                        grade_label = str(Fraction(str(decision["grade"]))) + (" (complete)" if decision["status"] == "complete" else "")
                    else:
                        prior_label = "3/4" if completion else "1/2"
                        grade_label = "1 (complete)" if completion else "3/4"
                    lines.append("| {} | {} | {} | {} |".format(
                        decision["atom"], prior_label, grade_label,
                        ("[Cross-family signed issue comment]("+decision["review_receipt"]["url"]+")" if assessment["map_version"] in {"1.35.0", "1.36.0", "1.37.0", "1.38.0", "1.39.0", "1.40.0"} else file_link(project,path,commit,"Cross-family review"))))
                lines += ["", ("The previous " + predecessor + " assessment, proof decisions and review history stay frozen."
                                if incremental else "The previous 1.12.0 spin, proof decisions and review history stay frozen."), ""]
            else:
                lines += [title, "",
                      file_link(project, "n1/milestones/" + criteria, pin, "Criteria") + " · "
                      + file_link(project, "n1/milestones/" + scope, pin, "Scope decisions")
                      + (" · " + file_link(project, "n1/research/overlap_adjoint_20261205/overlap_edge_scope_dec23.md",
                                           pin, "Overlap force and defect decisions")
                         if "overlap_edge_update" in assessment["scoring_revision"] else "")
                      + (" · " + file_link(project, "n1/research/overlap_adjoint_20261205/overlap_folded_scope_dec24.md",
                                           pin, "Overlap means decision")
                         if "overlap_means_update" in assessment["scoring_revision"] else "")
                      + (" · " + file_link(project, "n1/research/overlap_adjoint_20261205/overlap_full_activities_scope_dec24.md",
                                           pin, "Overlap step decision")
                         if "overlap_step_update" in assessment["scoring_revision"] else "")
                      + (" · " + file_link(project, "n1/research/overlap_adjoint_20261205/overlap_occupied_scope_dec24.md",
                                           pin, "Overlap trajectory decision")
                         if "overlap_trajectory_update" in assessment["scoring_revision"] else "")
                      + (" · " + file_link(project, "n1/research/overlap_adjoint_20261205/overlap_division_scope_dec25.md",
                                           pin, "Overlap induction decision")
                         if "overlap_induction_update" in assessment["scoring_revision"] else "")
                      + (" · " + file_link(project, "n1/research/overlap_adjoint_20261205/overlap_spectrum_scope_dec25.md",
                                           pin, "Overlap interaction witness decision")
                         if "overlap_witness_update" in assessment["scoring_revision"] else "")
                      + (" · " + file_link(project, "n1/research/overlap_adjoint_20261205/overlap_charged_scope_dec25.md",
                                           pin, "Overlap soft-mass decision")
                         if "overlap_mass_update" in assessment["scoring_revision"] else "")
                      + (" · " + file_link(project, "n1/research/overlap_adjoint_20261205/overlap_mixed_scope_dec25.md",
                                           pin, "Overlap joint coefficient decision")
                         if "overlap_mixed_update" in assessment["scoring_revision"] else "")
                      + ("".join(" · " + file_link(project, path, commit, label) for commit, path, label in (
                            (*source_id.split(":", 1), "Decision on " + item["atom"] + f", review {number}")
                            for item in decisions for number, source_id in enumerate(
                                (r["source"] for r in item["scope_reviews"]), 1)))
                         + ". On this route C14 is complete by its conjunction. The other split parents remain incomplete."
                         if spin else ". C14, D01, D04, D06, D07 and D10 remain incomplete." if spectral
                         else ". D03, E08 and E14–E16 remain incomplete." if ward
                         else ". The three original parent criteria remain incomplete."), "",
                      "| Route | Prior evidence | Allocation change | Proof change | New completions |",
                      "|---|---:|---:|---:|---|"]
                for route in project["routes"]:
                    name = route["id"]
                    values = [score_text(rational_score(audit[key][name], key, 100)) for key in
                              ("no_new_proof_route_scores_rational", "accounting_only_score_increment_rational",
                               "new_mathematical_score_increment_rational")]
                    atoms = [x["atom"] for x in decisions if x["route"] == name]
                    lines.append("| " + " | ".join([route["title"], *values, ", ".join(atoms) or "None"]) + " |")
                if spin:
                    lines += ["", file_link(project, SPIN_HISTORY + "assessment.json", pin, "Frozen 1.11.0 assessment")
                              + ". The change of spin alone awards nothing. Each row below is one stage of the revision.", "",
                              "| Stage | " + " | ".join(route["title"] for route in project["routes"]) + " |",
                              "|---|" + "---:|" * len(project["routes"])]
                    names = {"before": "Map 1.11.0", "transfer": "New spin, no new decision"}
                    for stage in assessment["scoring_revision"]["stages"]:
                        label = names.get(stage["stage"], stage["stage"].replace("decision", "After the decision on"))
                        lines.append("| " + " | ".join([label] + [score_text(rational_score(
                            stage["route_scores_rational"][route["id"]], "stage", 100)) for route in project["routes"]]) + " |")
                    lines += ["", *(item["atom"] + ". " + item["attribution"] for item in decisions[-1:])]
                elif spectral:
                    direct = assessment["direct_evidence_audit"]
                    lines += ["", file_link(project, "n1/milestones/history/map_1_10_0/assessment.json", pin,
                                            "Frozen 1.10.0 assessment") + " · " +
                              file_link(project, "n1/milestones/spectral_sources_evidence_1_11.md", pin,
                                        "Direct evidence for the inherited partial records"), "",
                              "Every credited active leaf now cites a proof. Reference corrections add zero points. "
                              "The native routes retain their historical availability rule.", "",
                              "| Route | Prior credit with empty references | Prior credit without a proof note | "
                              "Current credit without a proof note |", "|---|---:|---:|---:|"]
                    for route in project["routes"]:
                        amounts = [score_text(rational_score(direct[stage][route["id"]][kind]["credit"], kind, 100))
                                   for stage, kind in (("frozen", "empty"), ("frozen", "no_proof_note"),
                                                       ("live", "no_proof_note"))]
                        lines.append("| " + " | ".join([route["title"], *amounts]) + " |")
                elif ward:
                    lines += ["", file_link(project, "n1/milestones/history/map_1_9_0/assessment.json", pin,
                                            "The exact prior assessment includes the map 1.9.0 proof decisions.")]
                elif products:
                    lines += ["", file_link(project, "n1/milestones/history/map_1_8_0/assessment.json", pin,
                                            "The exact prior assessment includes the map 1.8.0 proof decisions.")]
            lines += ["", "The following graded migration and prior completion history are frozen at map 1.7.0.", ""]
        if graded:
            def graded_scores(name):
                return "; ".join(route["title"] + " " + score_text(rational_score(
                    graded_revision[name][route["id"]], name, assessment["total_points"])) for route in project["routes"])
            lines += [
                "Scoring rule `graded_v1`: on each route an atomic gate earns its weight times a grade. "
                "Defaults: complete 1, partial 1/2, open or blocked 0. A different grade (partial 1/4 or 3/4; "
                "open or blocked 1/4) needs a stated basis and sign-off by a reviewer from a different model family "
                "than the author. A status change still needs the full acceptance statement and a separate scope review.", "",
                "Map 1.6.0 route scores: {}. Graded migration increment: {}. Initial map 1.7.0 route scores: {}. "
                "Main-only: {} before, {} after.".format(
                    graded_scores("previous_route_scores_rational"), graded_scores("graded_increment_rational"),
                    graded_scores("revised_route_scores_rational"),
                    graded_scores("previous_main_only_route_scores_rational"),
                    graded_scores("revised_main_only_route_scores_rational")), "",
            ]
            if "main_publication" in assessment:
                publication = assessment["main_publication"]
                lines += ["**Main availability of earlier evidence**", "",
                          "All previously reviewed closures on both active routes were checked on "
                          + file_link(project, "docs/maintenance/reviews/main_evidence_20261213/README.md",
                                      publication["commit"], "the assessed main revision")
                          + ". This changes no scientific grade. Earlier completions count once. "
                          "The following status updates retain their separate review pins.", ""]
            if assessment.get("graded_status_reassessments"):
                lines += ["**Scientific reassessments relative to the frozen graded migration**", "",
                          "| Route | Gate | Status | Grade | Review |", "|---|---|---|---|---|"]
                for item in assessment["graded_status_reassessments"]:
                    commit, review_path = item["scope_review"].split(":", 1)
                    lines.append("| {} | {} | {} → {} | {} → {} | {} |".format(
                        item["route"], item["atom"], item["previous_status"], item["status"],
                        score_text(item["previous_grade"]), score_text(item["grade"]),
                        file_link(project, review_path, commit, "Scope review")))
                lines.append("")
            lines += ["**Completion record kept from map 1.6.0 (complete gates):**", ""]
        lines += [
            "Original map {} route scores: {}. ".format(
                revision.get("original_map_version", revision["from_map_version"]),
                "; ".join(route["title"] + " " + score_text(revision["original_route_scores"][route["id"]])
                          for route in project["routes"] if route["id"] in revision["original_route_scores"]))
            + file_link(project, historical, pin, "Original assessment")
            + ". The initial decimal increase is retrospective accounting for existing proof, not new mathematical credit. "
            + "This coordination page copies the pinned assessment and assigns no independent credit.", ""]
        if "previous_route_scores_rational" in revision:
            previous = str(PurePosixPath(source["assessment_path"]).parent / revision["previous_assessment_path"])
            def revision_scores(name):
                return "; ".join(route["title"] + " " + score_text(rational_score(
                    revision[name][route["id"]], name, assessment["total_points"]))
                    for route in project["routes"] if route["id"] in revision[name])
            if "accounting_only_score_increment_rational" in revision:
                accounting = revision_scores("accounting_only_score_increment_rational")
            else:
                accounting = "; ".join(route["title"] + " " + score_text(
                    rational_score(revision["no_new_proof_route_scores_rational"][route["id"]],
                                   "old evidence baseline", assessment["total_points"])
                    - rational_score(revision["previous_route_scores_rational"][route["id"]],
                                     "previous score", assessment["total_points"]))
                    for route in project["routes"])
            lines += [
                "Previous map {} route scores: {}. ".format(
                    revision["from_map_version"], revision_scores("previous_route_scores_rational"))
                + file_link(project, previous, pin, "Previous assessment") + ". "
                + "Applying map {} to the old evidence gives {}. ".format(
                    "1.6.0" if physical else assessment["map_version"], revision_scores("no_new_proof_route_scores_rational"))
                + "Historical accounting increase for this revision: {}. ".format(accounting)
                + "Historical mathematical increase accepted with this refinement: {}.".format(
                    revision_scores("new_mathematical_score_increment_rational")), ""]
            if revision.get("previously_unassessed_routes"):
                lines += ["Previously unassessed routes: {}. No prior score of zero is asserted; their initial old-evidence baseline is recorded separately from new mathematical credit.".format(
                    "; ".join(route["title"] for route in project["routes"]
                              if route["id"] in revision["previously_unassessed_routes"])), ""]
            if "assessment_updates" in assessment:
                updates = assessment["assessment_updates"]
                lines += ["**Later reviewed proof updates under the unchanged map:**", "",
                          "| Proof commit | New mathematical increase by route | Completed atomic gates |",
                          "|---|---|---|"]
                totals = {route["id"]: Fraction(0) for route in project["routes"]}
                for update in updates:
                    values = {route["id"]: rational_score(update["route_point_deltas_rational"][route["id"]],
                              "post-revision proof delta", assessment["total_points"]) for route in project["routes"]}
                    for route, value in values.items():
                        totals[route] += value
                    lines.append("| [`{0}`]({1}/commit/{0}) | {2} | {3} |".format(
                        update["commit"], url,
                        "; ".join(route["title"] + " " + score_text(values[route["id"]]) for route in project["routes"]),
                        ", ".join(update["completed_route_atoms"]) or "None"))
                lines += ["", "Post-revision mathematical increase: {}. Accounting increase: zero for every route. ".format(
                    "; ".join(route["title"] + " " + score_text(totals[route["id"]]) for route in project["routes"]))
                    + ("These historical weights predate the separately reviewed physical completions." if physical else
                       "The complete-gate weights equal the historical old-evidence baseline plus its accepted proof "
                       "increment plus these later proof increments; no historical proof is counted twice. "
                       "Graded credit of incomplete gates: {}.".format("; ".join(
                           route["title"] + " " + score_text(assessment["route_credit_breakdown"][route["id"]]["graded_incomplete_credit"])
                           for route in project["routes"])) if graded else
                       "The current scores above equal the historical old-evidence baseline plus its accepted proof increment "
                       "plus these later proof increments; no historical proof is counted twice."), ""]
    lines += [
        "## Task queue · 可领取任务", "",
        "Priority 1 is the first wave; 2–3 are queued extensions. 每个 issue 只有一位 human owner，可使用多个明确署名的 AI agents。",
        "领取前检查 issue assignees 和最新 comments；已有 owner 时先作为 reviewer 或协商拆分。这里不复制容易过期的 owner/status。", "",
        "| Priority | Task / live issue | Route · milestone | Entry task |",
        "|---:|---|---|---|"
    ]
    for task in sorted(task_document["tasks"], key=lambda item: (
            item["priority"], not item["entry_level"], item["route"] != "coordination", item["id"])):
        issue = "[#{0}]({1}/issues/{0})".format(task["issue_number"], url) if task["issue_number"] else "unpublished"
        scope = task["route"] + (" · [" + task["milestone"] + "](" + catalog + "#" + task["milestone"].lower() + ")" if task["milestone"] else "")
        lines.append("| {} | {} {} (`{}`) | {} | {} |".format(task["priority"], issue, table_text(task["title"]), task["id"], scope, "Yes / 可入门" if task["entry_level"] else "Research / 需背景"))
    lines += ["", "1. Read [CONTRIBUTING.md](CONTRIBUTING.md); reproduce the relevant pinned input.",
              "2. Claim one issue; record the human operator, agent assistance, branch and full base SHA.",
              "3. Deliver its bounded packet in a PR and obtain a separately attributed scope review.",
              "4. Close the task only after its deliverable is accepted. Scientific credit follows the separate milestone workflow.", "",
              "## Existing research PRs · 研究分支索引", "",
              ("These are historical research-PR evidence pins, with the current assessment contribution identified separately. 点击 PR 查看当前状态；stacked PR 的 base 分支需保留。"
               if assessment.get("schema_version") == 2 else
               "These were open at the snapshot. 点击 PR 查看当前状态；stacked PR 的 base 分支需保留。"), "",
              "| PR | Snapshot purpose | Base branch | Pinned head |", "|---|---|---|---|" ]
    for pr in sorted(project["pull_requests"], key=lambda item: item["number"]):
        lines.append("| [#{0}]({1}/pull/{0}) | {2} | `{3}` | [`{4}`]({1}/commit/{5}) |".format(
            pr["number"], url, table_text(pr["role"]), pr["base_ref"], pr["head_sha"][:12], pr["head_sha"]))
    lines += ["", "## Maintain this layer · 日常维护", "", "```sh",
              "python -I -B coordination/manage.py render", "python -I -B coordination/manage.py check", "```", "",
              "`check` checks metadata, pinned snapshot integrity, dependencies and this generated page. It does not validate analytic proofs or run the scientific calculations.",
              "变更研究判据或评分时，先按 milestone workflow review 并发布证据；随后更新 source pin 和其原样 assessment 副本。", ""]
    return "\n".join(lines)


def issue_body(project, task_document, task):
    url = repo_url(project)
    lines = ["## Scope / 任务范围", "", task["summary"], "",
             "- Task ID: `" + task["id"] + "`.",
             "- Route: `" + task["route"] + "`.",
             "- Milestone: `" + (task["milestone"] or "none — coordination only") + "`.",
             "- Priority: " + str(task["priority"]) + "; entry task: " + ("yes" if task["entry_level"] else "no") + ".",
             "- Input baseline: [`" + task["source_commit"] + "`](" + url + "/commit/" + task["source_commit"] + ").", "",
             "## Claim and review / 领取与署名", "",
             "GitHub assignee is the live human owner. Claim only if unassigned; re-read after assigning to detect concurrent claims. If another owner is present, agree a split or offer review before work.",
             "领取时记录 human operator、使用的 AI agent、branch、完整 base SHA、预期修改文件和下一份交付。Reviewer 必须与作者分别署名；AI review 要明确标注，不能冒充 external human refereeing。", "",
             "Keep live progress, blockers and handoff notes in this issue. Ownership/status are not duplicated in the JSON registry.", ""]
    headings = (("Prerequisites / 输入", "prerequisites"), ("Deliverables / 交付物", "deliverables"),
                ("Task acceptance / 本任务验收", "acceptance"), ("Excluded claims / 不由此推出", "excluded_claims"))
    for heading, key in headings:
        lines += ["## " + heading, ""]
        lines += ["- " + item for item in task[key]] or ["No additional prerequisite recorded."]
        lines.append("")
    lines += ["## File scope / 修改范围", ""] + ["- `" + item + "`" for item in task["file_scope"]] + ["",
              "## Pinned sources / 固定版本证据", ""]
    lines += ["- " + file_link(project, item["path"], item["ref"]) + " (`" + item["ref"] + "`)." for item in task["sources"]]
    if task["depends_on"]:
        index = {item["id"]: item for item in task_document["tasks"]}
        lines += ["", "## Task dependencies", ""]
        for dependency in task["depends_on"]:
            number = index[dependency]["issue_number"]
            lines.append("- " + dependency + (" (#" + str(number) + ")" if number else " (not yet published)"))
    lines += ["", "## Closing rule", "",
              "A merged packet may close this bounded task after its listed acceptance passes review. It does **not** mark the whole scientific milestone complete or award points. A valid obstruction or conditional result must retain its scope. A scientific status change needs the existing route-specific milestone acceptance and separate evidence review.",
              "", "[Shared coordination entry](" + url + "/blob/main/COORDINATION.md) · [Contributor guide](" + url + "/blob/main/CONTRIBUTING.md)", ""]
    return "\n".join(lines)


def check_generated(root, project, assessment, task_document):
    generated = root / "COORDINATION.md"
    require(generated.is_file(), "COORDINATION.md missing; run render")
    require(generated.read_text(encoding="utf-8") == render(project, assessment, task_document),
            "COORDINATION.md is stale; run render")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("render", "check", "issue-body"))
    parser.add_argument("task_id", nargs="?")
    parser.add_argument("--candidate", action="store_true", help="Explicit local-only proposed grade assessment check/render")
    args = parser.parse_args(argv)
    if (args.command == "issue-body") != bool(args.task_id):
        parser.error("issue-body requires one task ID; render/check take none")
    try:
        project, assessment, tasks, assessment_bytes = read_inputs(ROOT)
        if args.candidate and (args.command == "issue-body" or not (
                assessment["map_version"] == "1.13.0" or incremental_grade_version(assessment["map_version"]))):
            raise Invalid("candidate mode requires a local proposed grade check or render")
        validate(project, assessment, tasks, assessment_bytes,
                 published=args.command == "check" and not args.candidate, candidate=args.candidate)
        if args.candidate:
            print("LOCAL CANDIDATE ONLY; no published score or implementation receipt.")
        if args.command == "render":
            (ROOT / "COORDINATION.md").write_text(render(project, assessment, tasks), encoding="utf-8")
            print("Rendered COORDINATION.md; scientific status is unchanged.")
        elif args.command == "check":
            check_generated(ROOT, project, assessment, tasks)
            print("Coordination check passed: {} tasks, {} PR snapshots, pinned assessment intact. No scientific proof certification.".format(
                len(tasks["tasks"]), len(project["pull_requests"])))
        else:
            matches = [task for task in tasks["tasks"] if task["id"] == args.task_id]
            require(bool(matches), "unknown task ID: " + args.task_id)
            print(issue_body(project, tasks, matches[0]), end="")
    except (Invalid, OSError, ValueError, TypeError, KeyError) as error:
        print("coordination: " + str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
