"""Offline structural check of a pinned committee replay receipt and its logs.

This does not validate artifact provenance or run Lean. Run output must come
from the already-running operator, not from an untrusted standalone upload.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = {
    "YMReview.Acceptance." + n
    for n in "finite_law_on_family lattice_and_scale phase_and_os translation_ward operator_content leading_trace accepted_of_source combined_acceptance".split()
} | {
    "YMReview.OPE." + n
    for n in "from_source phase_difference constructed channel_assembly single_field".split()
}
TOOLS = {"comparator": "d03acab154d269c06e60e4de7e4cc85deebff94b",
         "lean4export": "4e7915201d3f9f04470d9eae002fa695f7cdc589"}
CONTROLS = {
    "accept": "Your solution is okay!",
    "statement_mismatch": "Challenge and solution theorem statement do not match: 'comparatorSmoke'",
    "forbidden_axiom": "Illegal axiom detected: 'unapproved'",
    "definition_mismatch": "Const does not match between challenge and target 'reference'",
}
TARGETS = ("submission", "acceptance", "ope")


def verify(run_dir):
    root = run_dir.resolve()
    r = json.loads((root / "result.json").read_text())
    def require(ok, message):
        if not ok:
            raise ValueError(message)
    require(r.get("stage") == "all" and r.get("status") == "passed", "not a passing all-stage receipt")
    require(r.get("source_build_present_at_start") is False, "clean original build not evidenced")
    require(r.get("started_utc") and r.get("finished_utc"), "missing run timestamps")
    for gate in ("integrity_before", "integrity_after"):
        i = r[gate]
        require(i.get("passed") is True and i.get("submission_files") == 9508 and i.get("review_modules") == 43, gate)
    require(r["integrity_before"] == r["integrity_after"], "opening/closing integrity mismatch")
    o = r["os_correspondence"]
    require(o.get("passed") is True and {a["name"] for a in o["declarations"] if a.get("whole_declaration_matches") is True} ==
            {"OSInnerProduct", "OsterwalderSchraderAxioms", "OSArityLinearGrowthCondition", "BorchersSequence"}, "OS correspondence")
    a = r["review"]
    require(a.get("modules") == 43 and a.get("warnings") == 0 and a.get("fresh_review_objects") is True, "review module coverage")
    require(len(a["declarations"]) == len(AXIOMS) and {v["name"] for v in a["declarations"]} == AXIOMS, "review axiom endpoint coverage")
    require(all(set(v["axioms"]) <= PERMITTED for v in a["declarations"] + a["all_reported_declarations"]), "unexpected review axiom")
    seen = {}
    for c in r["commands"]:
        name = c["name"]
        require(name not in seen and "/" not in name and "\\" not in name, "repeated or invalid command name")
        seen[name] = c

    def check(name, success=True, markers=(), suffix=()):
        require(name in seen, f"missing command: {name}")
        c = seen[name]
        code = c.get("exit_code")
        require(c.get("log") == name + ".log" and c.get("started_utc") and c.get("finished_utc") and
                c.get("expected_behavior") is True and type(code) is int and (code == 0) == success, f"{name}: exit or log mismatch")
        raw = c["command"]
        require(isinstance(raw, list) and raw and (not suffix or raw[-len(suffix):] == list(suffix)), f"{name}: command mismatch")
        p = root / c["log"]
        require(not p.is_symlink(), f"{name}: linked log")
        data = p.read_bytes()
        require(all(s.encode() in data for s in markers), f"{name}: missing diagnostic")
        return sha256(data).hexdigest()

    evidence = {}
    for n in TARGETS:
        cmd = "comparator-" + n
        evidence[n] = check(cmd, markers=("Your solution is okay!", "Lean default kernel accepts the solution"))
        argv = seen[cmd]["command"]
        require(len(argv) == 4 and argv[1] == "env" and
                Path(argv[2]).name == "comparator" and
                Path(argv[3]).name == n + ".json", f"{cmd}: wrong config")
    check("dependency-cache", suffix=("exe", "cache", "get"))
    check("submission-build", suffix=("build", "WilsonReference", "WilsonConstruction"))
    review = [n for n in seen if n.startswith("review-")]
    require(len(review) == 43, "missing raw review logs")
    for n in review: check(n)
    require(len(r["tools"]) == len(TOOLS) and {t["name"]: t["revision"] for t in r["tools"]} == TOOLS, "wrong tool revisions")
    require(r.get("controls_passed") is True, "missing controls gate")
    for n, marker in CONTROLS.items(): check("control-" + n, n == "accept", (marker,))
    return evidence


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("run_directory", type=Path)
    try:
        evidence = verify(p.parse_args().run_directory)
    except (ValueError, KeyError, TypeError, OSError) as e:
        p.exit(1, f"REJECT: {e}\n")
    print(json.dumps({"status": "structural_match_only", "endpoint_log_sha256": evidence}, indent=2))
