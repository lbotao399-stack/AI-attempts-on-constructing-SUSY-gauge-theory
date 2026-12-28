"""Replay the exact proof modules and check reviewed Xu mass-gap evidence."""
import csv
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[2] / "lean"
CORE = runpy.run_path(str(BASE / "verify_lean_suite.py"))
CLEAN = CORE["strip_lean_comments_and_strings"]
DECL = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:protected\s+|noncomputable\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)\b"
)
AUDIT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
EXTRA = re.compile(r"\b(?:native_decide|run_tac|axioms|opaque)\b")
REVISION = "c44e0c8ee63ca166450922a373c7409c5d26b00b"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(*cmd, env=None, input=None):
    proc = subprocess.run(cmd, cwd=HERE, env=env, input=input, capture_output=True, text=True, timeout=360)
    if proc.returncode or proc.stderr.strip():
        raise RuntimeError(f"{cmd} exited {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout.strip()


def blob(path, expected):
    require(run("git", "hash-object", str(path)) == expected, f"changed evidence {path}")


VERSION = "2.0"
TARGET = "Unconditional mass gap for constructed four-dimensional untwisted N=1 SU(2) SYM, Xu (1.3) and invariant mass"
RUBRIC_BLOB = "a36c5c6a2a384aa23063c272dc9dca9d57bed253"
U1_TARGET = "XuGap.ActualLatticeMassGapStatement"
U1_TARGET_MODULE = "XuGap.ActualLatticeMassGapStatement"
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_\']*(?:\.[A-Za-z_][A-Za-z0-9_\']*)+")
PREMISE_ID = re.compile(r"[A-Za-z0-9_.-]+")
OBLIGATIONS = (
    "construction", "limits", "sector", "fields", "susy", "multiplet",
    "chiral", "estimates", "spectrum",
)


def unique_keys(entries):
    record = {}
    for key, value in entries:
        require(key not in record, f"duplicate key {key}")
        record[key] = value
    return record


def validate_gates(rows, data):
    require(data["version"] == VERSION and data["target"] == TARGET, "unexpected Xu target")
    weights = {row["id"]: int(row["weight"]) for row in rows}
    require(len(weights) == len(rows), "duplicate gate")
    require(weights.pop("H1", None) == 0 and weights.pop("U1", None) == 8, "terminal gates")
    require(all(w > 0 for w in weights.values()) and sum(weights.values()) == 92,
            "conditional subtotal")
    evidence = data["evidence"]
    require(set(evidence) <= weights.keys() | {"H1"}, "unrecognized Lean gate")
    if "H1" in evidence:
        require(weights.keys() <= evidence.keys(), "missing predecessors")
        require(len(evidence["H1"]) == 2, "one composed theorem required")
    if data["completion"] is not None:
        require("H1" in evidence, "missing conditional composition")


def reviewed_file(relative, pin):
    path = (HERE / relative).resolve(strict=True)
    require(path.is_relative_to(HERE.parents[2]) and path.is_file(), "review file outside repository")
    blob(path, pin)
    return path


def proof_revision(data, review, gate):
    """Check the entire replayed proof suite at the revision seen by a reviewer."""
    revision = review["input"]
    require(re.fullmatch("[0-9a-f]{40}", revision) is not None, f"{gate} revision")
    require(run("git", "rev-parse", "--verify", revision + "^{commit}") == revision, f"{gate} input")
    root = HERE.parents[2]
    dirs = [str((HERE / "XuGap").relative_to(root)), str(BASE.relative_to(root))]
    tree = run("git", "-C", str(root), "ls-tree", "-rz", "--full-tree", revision, "--", *dirs)
    pins = {}
    for line in tree.split("\0"):
        if line:
            meta, path = line.split("\t", 1)
            pins[path] = meta.split()[2]
    require(data["modules"], f"missing {gate} proof modules")
    for tag, pin in data["modules"].items():
        folder = HERE if tag.startswith("XuGap.") else BASE
        source = (folder / Path(*tag.split(".")).with_suffix(".lean")).relative_to(root)
        require(pins.get(str(source)) == pin, f"{gate} source {tag}")
    return revision


def exact_review(review, gate, expected):
    page = reviewed_file(review["file"], review["blob"])
    reserved = re.compile(rf"^{gate}\b", re.IGNORECASE)
    found = [s.strip() for s in page.read_text().splitlines() if reserved.match(s.strip())]
    require(sorted(found) == sorted(expected), f"inconsistent {gate} review")


def completion_review(data, checked):
    """Bind the reviewed unconditional Lean theorem and its physical application of H1."""
    entry = data["completion"]
    if entry is None:
        return None
    require(isinstance(entry, dict) and set(entry) == {"review", "h1_theorem", "theorem", "target", "signature", "premises", "proofs"},
            "missing U1 dossier")
    review = data["reviews"][entry["review"]]
    require(all(review["blob"] != data["reviews"][record[0]]["blob"]
                for record in data["evidence"].values()), "U1 needs a separate review")
    require(entry["h1_theorem"] == data["evidence"]["H1"][1], "different H1 theorem")
    theorem = entry["theorem"]
    require(isinstance(theorem, str) and theorem != entry["h1_theorem"],
            "U1 needs a distinct unconditional theorem")
    require(theorem in checked, "U1 theorem unchecked")
    require(entry["target"] == U1_TARGET, "U1 target mismatch")
    require(U1_TARGET_MODULE in data["modules"], "missing U1 target module")
    require(all(theorem not in record[1:] for record in data["evidence"].values()),
            "U1 theorem already credited")
    revision = proof_revision(data, review, "U1")
    expected = ["U1 decision ACCEPT", f"U1 input {revision}",
                f"U1 H1 {entry['h1_theorem']}", f"U1 theorem {theorem}",
                f"U1 target {U1_TARGET} {data['modules'][U1_TARGET_MODULE]}"]
    locations = set()
    proofs = entry["proofs"]
    require(set(proofs) == set(OBLIGATIONS), "incomplete U1 obligations")
    # Each inventoried premise has its own pinned row and explicit checked
    # supplier names. Review establishes the inventory is semantically complete.
    premises = entry["premises"]
    require(isinstance(premises, dict) and premises and all(
        isinstance(k, str) and PREMISE_ID.fullmatch(k) for k in premises), "missing U1 premise rows")
    sections = {"signature": entry["signature"], **proofs,
                **{"premise:" + key: item for key, item in premises.items()}}
    for name, item in sections.items():
        fields = {"file", "blob", "heading"} | ({"suppliers"} if name != "signature" else set())
        require(isinstance(item, dict) and set(item) == fields, f"{name} proof fields")
        if name != "signature":
            suppliers = item["suppliers"]
            require(isinstance(suppliers, list) and suppliers and all(
                isinstance(s, str) and s in checked and s != theorem and s != U1_TARGET
                for s in suppliers) and len(set(suppliers)) == len(suppliers), f"{name} unchecked or missing suppliers")
            expected.extend(f"U1 supplier {name} {s}" for s in suppliers)
        page = reviewed_file(item["file"], item["blob"])
        require(item["blob"] != review["blob"] and page.suffix == ".md", f"{name} proof")
        rel = page.relative_to(HERE.parents[2])
        require(run("git", "rev-parse", f"{revision}:{rel}") == item["blob"], f"{name} input")
        heading = item["heading"]
        require(re.fullmatch(r"#{1,6} \S.*", heading) is not None
                and page.read_text().splitlines().count(heading) == 1, f"{name} location")
        location = item["blob"], heading
        require(location not in locations, f"repeated proof location {name}")
        locations.add(location)
        expected.append(f"U1 {name} {item['blob']} {heading}")
    exact_review(review, "U1", expected)
    return review


def read_inputs():
    blob(HERE / "rubric.tsv", RUBRIC_BLOB)
    with (HERE / "rubric.tsv").open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    data = json.loads((HERE / "evidence.json").read_text(), object_pairs_hook=unique_keys)
    validate_gates(rows, data)
    for tag, item in data["reviews"].items():
        page = reviewed_file(item["file"], item["blob"])
        content = page.read_text()
        require(item["input"] in content and "ACCEPT" in content, f"unmatched review {tag}")
    require((HERE / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0", "toolchain")
    pinned = json.loads((HERE / "lake-manifest.json").read_text())["packages"]
    require([p["rev"] for p in pinned if p["name"] == "mathlib"] == [REVISION], "Mathlib pin")
    for p in pinned:
        directory = HERE / ".lake" / "packages" / p["name"]
        require(run("git", "-C", str(directory), "rev-parse", "HEAD") == p["rev"], p["name"])
    return rows, data


def audit(text, code, tag):
    flat = re.sub(r"\n[ \t]+", " ", text)
    names = set()
    for line in flat.splitlines():
        match = AUDIT.fullmatch(line)
        require(match is not None, f"{tag} unaudited compiler message {line!r}")
        name, ax = match.groups()
        found = set(ax.split(", ")) if ax else set()
        require(found <= CORE["ALLOWED_AXIOMS"], f"{tag} {name} {found}")
        require(name not in names, f"{tag} repeated declaration {name}")
        names.add(name)
    prefix = tag.split(".")[0] + "."
    public = {prefix + name for name in DECL.findall(code)}
    if tag == U1_TARGET_MODULE:
        # Audit the pinned target definition as well, but do not treat it as a theorem supplier.
        public.add(U1_TARGET)
    require(public == names and names, f"{tag} audit mismatch {public ^ names}")
    return names


def check_unconditional_type(data, owners, env):
    """Use Lean itself against the pinned target, before the replay overlay is removed."""
    entry = data["completion"]
    if entry is None:
        return False
    name = entry["theorem"]
    require(entry["target"] == U1_TARGET and U1_TARGET_MODULE in data["modules"], "missing U1 target module")
    require(isinstance(name, str) and LEAN_NAME.fullmatch(name) and name in owners,
            "U1 theorem not replayed")
    module = owners[name]
    require(LEAN_NAME.fullmatch(module) and module in data["modules"], "U1 theorem module")
    imports = "\n".join("import " + tag for tag in sorted({U1_TARGET_MODULE, module}))
    code = imports + f"\nexample : Prop := {U1_TARGET}\nexample : {U1_TARGET} := {name}\n"
    require(not run("lean", "-j2", "--trust=0", "--stdin", env=env, input=code), "U1 typed target diagnostics")
    return True


def replay(data):
    require("version 4.19.0," in run("lean", "--version"), "unexpected compiler")
    expected = {tag for tag in data["modules"] if tag.startswith("XuGap.")}
    require(expected == {"XuGap." + f.stem for f in (HERE / "XuGap").glob("*.lean")}, "module list")
    checked = set()
    owners = {}
    with tempfile.TemporaryDirectory(prefix="xu-check-") as scratch:
        out = Path(scratch)
        paths = run("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep)
        local = (HERE / ".lake/build/lib/lean").resolve()
        paths = [f for f in paths if (HERE / f).resolve() != local]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *paths]), LEAN_NUM_THREADS="2")
        for tag, pin in data["modules"].items():
            root = HERE if tag in expected else BASE
            rel = Path(*tag.split(".")).with_suffix(".lean")
            src = root / rel
            blob(src, pin)
            code = CLEAN(src.read_text(encoding="utf-8"))
            require(not CORE["FORBIDDEN_TOKENS"].search(code), f"forbidden code {tag}")
            require(not EXTRA.search(re.sub(r"#print\s+axioms", "", code)), f"extra trust {tag}")
            obj = out / rel.with_suffix(".olean")
            obj.parent.mkdir(exist_ok=True, parents=True)
            log = run("lean", "-j2", "--trust=0", "-R", str(root), "-o", str(obj), str(src), env=env)
            names = audit(log, code, tag)
            if tag == U1_TARGET_MODULE:
                names.remove(U1_TARGET)
            require(not names.intersection(checked), f"duplicate {tag}")
            checked.update(names)
            owners.update({name: tag for name in names})
            print(f"{tag}  {len(names)} checked", flush=True)
        umbrella = (HERE / "XuGap.lean").read_text().splitlines()
        require(umbrella and all(line.startswith("import ") and line[7:] in expected for line in umbrella),
                "unexpected umbrella content")
        require(not run("lean", "-j2", "--trust=0", "XuGap.lean", env=env), "umbrella warnings")
        u1_typed = check_unconditional_type(data, owners, env)
    return checked, u1_typed


def score(rows, data, checked, u1_typed=False):
    validate_gates(rows, data)
    tags = set()
    for gate, record in data["evidence"].items():
        review, *theorems = record
        require(review in data["reviews"] and theorems, f"missing evidence {gate}")
        require(len(set(theorems)) == len(theorems), f"repeated theorem {gate}")
        require(set(theorems) <= checked, f"{gate} unchecked {set(theorems) - checked}")
        require(not tags.intersection(theorems), f"duplicate theorem credit {gate}")
        tags.update(theorems)
    earned = set(data["evidence"])
    if "H1" in earned:
        key, name = data["evidence"]["H1"]
        h = data["reviews"][key]
        require(all(h["blob"] != data["reviews"][record[0]]["blob"]
                    for gate, record in data["evidence"].items() if gate != "H1"), "H1 scope review")
        revision = proof_revision(data, h, "H1")
        exact_review(h, "H1", [f"H1 input {revision}", f"H1 ACCEPT {name}"])
    if completion_review(data, checked) is not None:
        require(u1_typed, "U1 theorem target not checked")
        earned.add("U1")
    return sum(int(r["weight"]) for r in rows if r["id"] in earned)


def report(rows, data, total):
    applied = data["completion"] is not None
    composed = "checked" if "H1" in data["evidence"] else "open"
    outcome = "accepted" if applied else "open"
    lines = [
        "# Xu mass gap for constructed SU(2) SYM",
        "",
        f"Rubric {data['version']} · **{total}/100** · SU(2) · [paper v2](https://arxiv.org/abs/2612.20720v2)",
        "",
        f"**Unconditional mass gap {outcome}.** Conditional steps {total - (8 if applied else 0)}/92. "
        f"Conditional composition H1 {composed}.",
        "",
        "Only a complete proof for the constructed theory can earn 100. H1 is required and carries zero points. "
        "The last eight points require a distinct trust-zero theorem of the pinned unconditional target and a separately reviewed discharge of every physical input.",
        "See the [completion standard](COMPLETION.md), [scope](README.md) and [proof pins](evidence.json).",
        "",
        "| Gate | Points | Source | Decision | Required proof |",
        "|---|---:|---|---|---|",
    ]
    for row in rows:
        evidence = data["evidence"].get(row["id"])
        decision = f'[Checked]({data["reviews"][evidence[0]]["file"]})' if evidence else "Open"
        if row["id"] == "U1" and applied:
            decision = f'[Accepted]({data["reviews"][data["completion"]["review"]]["file"]})'
        lines.append(f'| {row["id"]} | {row["weight"]} | {row["source"]} | {decision} | {row["criterion"]} |')
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--render"]), "usage: verify.py [--render]")
    rows, data = read_inputs()
    checked, u1_typed = replay(data)
    total = score(rows, data, checked, u1_typed)
    page = report(rows, data, total)
    dst = HERE / "SCORE.md"
    if sys.argv[1:]:
        dst.write_text(page)
    require(dst.read_text() == page, "stale rubric page")
    status = "accepted" if data["completion"] is not None else "open"
    print(f"Xu mass gap {total}/100  (unconditional proof {status}, {len(checked)} audited declarations)")
