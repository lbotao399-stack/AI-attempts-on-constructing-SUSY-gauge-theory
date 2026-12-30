"""Build the construction crosswalk from the ledger and individually inspected witnesses."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEDGER = ROOT / "n1/milestones/ledger.json"
PIN = "e39c7d74f1c539a5c70718b99a474a68bf8badbf0271f85dffbc466b1c5f979f"
ROUTE = "adjoint_overlap"
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
FAMILIES = {
    "A": "Regulated measure and sources",
    "B": "Physical regulator and joint tuning",
    "C": "Blocking and uniform estimates",
    "D": "Limits, reconstruction and sectors",
    "E": "Currents, insertions and contacts",
    "F": "Charge operators and algebra",
}
ORIGINS = {"finite", "algebra", "ledger", "note", "continuum", "products"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def table(path, fields):
    with (HERE / path).open(encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f, delimiter="\t")
        require(reader.fieldnames == fields.split(), path)
        rows = list(reader)
    for row in rows:
        require(None not in row and all(v and v.strip() == v for v in row.values()), row)
    return rows


def leaves(row):
    if row.get("credit_parts"):
        for child in row["credit_parts"]:
            yield from leaves(child)
    else:
        yield row


def population():
    raw = LEDGER.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == PIN, "Review changes to the ledger before remapping")
    data = json.loads(raw)
    require(data["map_version"] == "1.40.0", "ledger version")
    refs = {e["id"]: e for e in data["evidence"]}
    require(len(refs) == len(data["evidence"]), "duplicate evidence ID")
    gates, used = {}, set()
    edges = 0
    for parent in data["milestones"]:
        for leaf in leaves(parent):
            key = leaf["id"]
            require(key not in gates and key[0] in FAMILIES, key)
            route = leaf["routes"][ROUTE]
            require(route["status"] == "complete", key)
            direct = set()
            for item in route["closure_evidence"]:
                ref = refs[item["source"]]
                require(ref["id"] == ref["commit"] + ":" + ref["path"], ref["id"])
                used.add(ref["id"])
                edges += 1
                if ref["path"].endswith(".lean"):
                    direct.add((ref["path"], ref["blob_sha"]))
            gates[key] = dict(
                parent=parent["id"], title=leaf["title"], conditions=leaf["acceptance"],
                route=leaf.get("route_acceptance", parent.get("route_acceptance", {})).get(ROUTE, []),
                boundary=leaf.get("scope_boundary", parent.get("scope_note", "")),
                refs=len(route["closure_evidence"]), direct=direct,
            )
    require((len(gates), sum(len(g["conditions"]) for g in gates.values()), edges, len(used))
            == (103, 322, 2169, 773), "changed population")
    require([k for k, g in gates.items() if g["direct"]] == ["D01.2", "E07.2"], "Lean citations")
    require(len(set().union(*(g["direct"] for g in gates.values()))) == 11, "Lean sources")
    return gates


def witnesses(gates):
    rows = table("witnesses.tsv", "gate clauses theorem origin source line blob axioms proved retained")
    seen, locations, by_gate = set(), {}, {key: [] for key in gates}
    for row in rows:
        key, decl, origin = row["gate"], row["theorem"], row["origin"]
        require((key, decl) not in seen and origin in ORIGINS, row)
        seen.add((key, decl))
        nums = row["clauses"].split(",")
        require(len(set(nums)) == len(nums) and all(
            n in {str(j+1) for j in range(len(gates[key]["conditions"]))} for n in nums), row)
        rel = row["source"]
        path = (ROOT / rel).resolve()
        require(path.is_relative_to(ROOT) and path.suffix == ".lean" and
                path.relative_to(ROOT).as_posix() == rel, rel)
        raw = path.read_bytes()
        digest = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        require(digest == row["blob"], f"review changed source {rel}")
        require((origin == "ledger") == ((rel, digest) in gates[key]["direct"]), decl)
        line = int(row["line"])
        source = raw.decode().splitlines()
        require(0 < line <= len(source), decl)
        name = decl.split(".")[-1]
        require(re.match(r"^(?:theorem|lemma) (?:[\w.]+\.)?" + re.escape(name) + r"(?:\s|:|$)",
                         source[line-1]), f"declaration anchor {decl}")
        axes = [] if row["axioms"] == "none" else row["axioms"].split()
        require(axes == sorted(set(axes)) and set(axes) <= AXIOMS, decl)
        entry = rel, digest, line, row["axioms"]
        require(locations.setdefault(decl, entry) == entry, f"ambiguous source {decl}")
        by_gate[key].append(row)
    return by_gate


def escape(s):
    return s.replace("|", "&#124;").replace("\n", " ")


def render():
    gates = population()
    tasks = table("interfaces.tsv", "gate remaining_obligation")
    require([t["gate"] for t in tasks] == list(gates), "one interface per ledger leaf in order")
    by_gate = witnesses(gates)
    index = ["# Construction Lean Coverage Map", "",
             "Each row records a remaining construction obligation. **Conditional** means at least",
             "one named component was checked. **Unmapped** means this audit has no such entry.",
             "Both leave the gate open in Lean. Read the [method](README.md) and the",
             "[exact acceptance clauses](CLAUSES.tsv) before interpreting any row.", ""]
    proofs = ["# Checked components and their premises", "",
              "The numbers within each heading refer to the local one-based acceptance list in",
              "[CLAUSES.tsv](CLAUSES.tsv). The [source manifest](witnesses.tsv) pins each declaration.",
              "Each entry records only the stated implication. A whole gate needs every clause on",
              "one physically instantiated construction.", ""]
    clauses = io.StringIO()
    writer = csv.writer(clauses, delimiter="\t", lineterminator="\n")
    writer.writerow("gate parent clause acceptance route_acceptance_json scope_boundary citations "
                    "direct_lean_files status witnesses remaining_gate_obligation".split())
    for family, title in FAMILIES.items():
        index.extend([f"## {family} · {title}", "",
                      "| Gate | Clauses | Evidence in Lean | Remaining obligation |",
                      "| --- | ---: | --- | --- |"])
        for task in tasks:
            key, gap = task["gate"], task["remaining_obligation"]
            if key[0] != family:
                continue
            gate, items = gates[key], by_gate[key]
            status = "Unmapped"
            if items:
                status = f"[Conditional](PROOFS.md#{key.lower().replace('.', '')})"
                proofs.extend([f"## {key}", "", gate["title"], "",
                               "| Clauses | Declaration | Proved component | Retained input or limit |",
                               "| --- | --- | --- | --- |"])
                for row in items:
                    link = "../../../" + row["source"] + "#L" + row["line"]
                    proofs.append(f"| {row['clauses']} | [`{row['theorem']}`]({link}) | "
                                  f"{escape(row['proved'])} | {escape(row['retained'])} |")
                proofs.append("")
            index.append(f"| {key} | {len(gate['conditions'])} | {status} | {escape(gap)} |")
            for j, clause in enumerate(gate["conditions"], 1):
                names = [r["theorem"] for r in items if str(j) in r["clauses"].split(",")]
                writer.writerow([key, gate["parent"], j, clause,
                                 json.dumps(gate["route"], ensure_ascii=False), gate["boundary"],
                                 gate["refs"], len(gate["direct"]),
                                 "conditional" if names else "unmapped", " ".join(names), gap])
        index.append("")
    names = {r["theorem"] for group in by_gate.values() for r in group}
    print("103 gates, 322 acceptance clauses,", len(names), "named theorems across",
          sum(bool(v) for v in by_gate.values()), "gates. No gate-level certification.")
    return {"GATES.md": "\n".join(index), "PROOFS.md": "\n".join(proofs),
            "CLAUSES.tsv": clauses.getvalue()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail on any stale output")
    args = parser.parse_args()
    for filename, content in render().items():
        path = HERE / filename
        data = content.encode()
        if args.check:
            require(path.read_bytes() == data, f"regenerate {filename}")
        else:
            path.write_bytes(data)


if __name__ == "__main__":
    main()
