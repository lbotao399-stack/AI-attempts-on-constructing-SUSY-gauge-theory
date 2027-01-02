"""Validate the SU(3) map and compute exact reviewed and proposed totals."""
import argparse
import csv
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PINS = {
    "../milestones/ledger.json": "e39c7d74f1c539a5c70718b99a474a68bf8badbf0271f85dffbc466b1c5f979f",
    "CONTRACT.md": "80c002c2899c566fcdec6f3f1402ce84675d415c26356192080c73011ec897ca",
    "migration.tsv": "1ff24982e50a0fb19217a612acbeb74d65baaef3bbdadff5147dc3f9c4442dd0",
}
BUDGET = dict(zip("ABCDEF", (12, 12, 32, 16, 20, 8)))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key")
    return obj


def load(name):
    return json.loads((ROOT / name).read_text(), object_pairs_hook=unique)


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def catalog():
    for name, expected in PINS.items():
        require(digest(ROOT / name) == expected, f"map changed: {name}")
    ledger = load("../milestones/ledger.json")
    with (ROOT / "migration.tsv").open() as f:
        rows = list(csv.reader(f, delimiter="\t"))[1:]
    require([r[0] for r in rows] == [m["id"] for m in ledger["milestones"]], "map mismatch")
    weights, scope = {}, {}

    def visit(node, w, ancestors):
        path = ancestors + [node]
        parts = node.get("credit_parts")
        if not parts:
            key = node["id"]
            require(key not in weights and w > 0, key)
            weights[key] = w
            scope[key] = path
            return
        units = sum(p["credit_units"] for p in parts)
        for p in parts:
            visit(p, w * p["credit_units"] / units, path)

    for (_, weight, extra), m in zip(rows, ledger["milestones"]):
        m["migration"] = extra
        visit(m, Fraction(weight), [])
    require(len(weights) == 103, "leaf count")
    for group, budget in BUDGET.items():
        require(sum(v for k, v in weights.items() if k.startswith(group)) == budget, group)
    return weights, scope


def attachment(directory, name, pin):
    file = ROOT / directory / name
    require(name == Path(name).name and file.suffix == ".md"
            and file.resolve().parent == (ROOT / directory).resolve()
            and file.is_file() and digest(file) == pin
            and file.read_text().strip(), f"invalid attachment: {name}")
    return file.read_text()


def evaluate(weights, submissions, decisions):
    require(isinstance(submissions, dict) and isinstance(decisions, dict)
            and decisions.keys() <= submissions.keys() <= weights.keys(), "unknown/unsubmitted gate")
    receipts, active, accepted, proposed = {}, set(), set(), set()

    def visit(key):
        if key in receipts:
            return receipts[key]
        require(key not in active, f"circular dependency: {key}")
        active.add(key)
        s = submissions[key]
        require(set(s) == {"author", "files", "section", "requires"}
                and s["author"].strip() and s["section"].strip() and s["files"], key)
        for name, pin in s["files"].items():
            attachment("proofs", name, pin)
        deps = s["requires"]
        require(isinstance(deps, list) and len(deps) == len(set(deps))
                and set(deps) <= submissions.keys(), f"missing dependency: {key}")
        if key == "F10":
            require(set(deps) == set(weights) - {key}, "final join incomplete")
        inputs = [visit(d) for d in deps]
        blob = json.dumps([PINS, key, s, inputs], sort_keys=True).encode()
        receipt = receipts[key] = sha256(blob).hexdigest()
        active.remove(key)
        decision = decisions.get(key)
        if key in decisions:
            require(set(decision) == {"verdict", "reviewer", "type", "file", "sha256", "receipt"}
                    and decision["receipt"] == receipt
                    and decision["verdict"] in ("accept", "reopen")
                    and decision["type"] in ("AI", "human")
                    and decision["reviewer"].strip()
                    and decision["reviewer"].strip().casefold() != s["author"].strip().casefold(),
                    f"invalid review: {key}")
            note = attachment("reviews", decision["file"], decision["sha256"])
            require(receipt in note and decision["reviewer"] in note and key in note
                    and decision["verdict"] in note, f"review binding: {key}")
            if decision["verdict"] == "reopen":
                return receipt
            if set(deps) <= accepted:
                accepted.add(key)
        if set(deps) <= proposed:
            proposed.add(key)
        return receipt

    for key in submissions:
        visit(key)
    return accepted, proposed, receipts


def show_gate(scope, key):
    """Resolve an atomic gate or a parent, preserving every inherited clause."""
    for path in scope.values():
        for i, label in enumerate(path):
            if label["id"] != key:
                continue
            for n in path[:i+1]:
                print(n["id"], n["title"])
                print(*n["acceptance"], sep="\n")
                for clause in n.get("route_acceptance", {}).get("adjoint_overlap", []):
                    print(clause)
                for field in ("scope_note", "scope_boundary", "credit_conjunction",
                              "credit_refinement_conjunction", "common_witness_rule", "migration"):
                    if n.get(field):
                        print(n[field])
                for field in ("dependencies", "depends_on_parts"):
                    if n.get(field):
                        print("Map 1.40 dependencies", *n[field])
            if label.get("credit_parts"):
                print("Subgates", *(child["id"] for child in label["credit_parts"]))
            return
    raise ValueError(f"unknown gate {key}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gate", help="show original requirements plus migration test")
    parser.add_argument("--list", action="store_true", help="print all leaf weights and receipts")
    parser.add_argument("--baseline", action="store_true", help="replay the empty starting state")
    args = parser.parse_args()
    weights, scope = catalog()
    if args.gate:
        try:
            show_gate(scope, args.gate)
        except ValueError as error:
            parser.error(str(error))
    submissions, decisions = ({}, {}) if args.baseline else (load("submissions.json"), load("decisions.json"))
    reviewed, proposed, receipts = evaluate(weights, submissions, decisions)
    if args.list:
        for k, weight in weights.items():
            state = "reviewed" if k in reviewed else "proposed" if k in proposed else "open"
            print(k, weight, state, receipts.get(k, "-"))
    print("SU(3) overlap v1.0 | reviewed | proposed incl. reviewed | budget")
    for prefix in [*BUDGET, ""]:
        totals = [sum(weights[k] for k in keys if k.startswith(prefix))
                  for keys in (reviewed, proposed, weights)]
        print(prefix or "Total", *(f"{float(v):.3f}" for v in totals), sep=" | ")
    print(f"{len(reviewed)}/103 reviewed, {len(proposed)}/103 proposed including reviewed")


if __name__ == "__main__":
    main()
