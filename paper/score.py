#!/usr/bin/env python3
"""Compute the referee-readiness score defined in README.md."""
import hashlib, json, re, subprocess, sys
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAPER, FORMAL = ROOT / "paper", ROOT / "formal"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPO = "lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory"


def load(path, default):
    return json.loads(path.read_text()) if path.exists() else default


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None


def tracked(*args):
    out = subprocess.run(["git", "-C", str(ROOT), "ls-files", "-z", *args],
                         check=True, capture_output=True, text=True).stdout
    return sorted(p for p in out.split("\0") if p)


def formal_digest():
    """Digest of every source in formal/ except the receipt itself and the documentation, which Lean does not read."""
    h = hashlib.sha256()
    for p in sorted(FORMAL.rglob("*")):
        rel = p.relative_to(FORMAL).as_posix()
        if p.is_file() and rel != "receipt.json" and p.suffix != ".md" and "/." not in "/" + rel and "__pycache__" not in rel:
            h.update(f"{rel}\0{sha(p)}\n".encode())
    return h.hexdigest()


def front_page():
    text = (ROOT / "README.md").read_text()
    files = set(tracked())
    dirs = {"/".join(f.split("/")[:i]) for f in files for i in range(1, f.count("/") + 1)}
    dead = [t for t in re.findall(r"\]\(([^)#\s]+)", text)
            if not re.match(r"[a-z]+:", t) and t.strip("/") not in files | dirs]
    return len(text.splitlines()), dead


def compute(live=False):
    claims = load(PAPER / "claims.json", {})
    steps = claims["steps"]
    receipt = load(FORMAL / "receipt.json", {})
    if receipt.get("source") != formal_digest():
        receipt = {}
    proved = receipt.get("theorems", {})

    def is_proved(names):
        return bool(names) and all(n in proved and set(proved[n]) <= AXIOMS for n in names)

    done = [s["id"] for s in steps if s["lean"] and is_proved(s["lean"]["theorems"])]
    target = claims["target"]
    st = receipt.get("statement", {})
    tex_path = PAPER / "main.tex"
    tex = tex_path.read_text() if tex_path.exists() else ""
    build = load(PAPER / "build.json", {})
    built = bool(tex) and build.get("tex") == sha(tex_path) and (PAPER / "main.pdf").exists()
    once = [s["id"] for s in steps if tex.count("\\step{%s}" % s["id"]) == 1]
    cold = load(PAPER / "cold_read.json", {})
    state_path = PAPER / "repo_state.json"
    state = load(state_path, {"open_pull_requests": 100, "date": None})
    if live:
        pages = subprocess.run(
            ["gh", "api", "--paginate", f"repos/{REPO}/pulls?state=open&per_page=100", "--jq", ".[].number"],
            check=True, capture_output=True, text=True).stdout.split()
        date = subprocess.run(["date", "-u", "+%Y-%m-%d"], capture_output=True, text=True).stdout.strip()
        state = {"open_pull_requests": len(pages), "date": date}
        state_path.write_text(json.dumps(state) + "\n")
    lines, dead = front_page()
    kinds = load(ROOT / "n1/research/classification.json", {})
    research = {p.split("/")[2] for p in tracked("n1/research") if p.count("/") > 2}
    marked = {d for d in research if kinds.get(d) in ("used", "superseded", "independent")}
    toolchains = [p for p in tracked() if p.endswith("lean-toolchain")]
    reviews = [r for s in steps for r in s["reviews"]] + target["reviews"]
    def accepting(x):
        """Families other than the author's whose latest review accepts."""
        last = {r["family"]: r["verdict"] for r in x["reviews"]}
        return {f for f, v in last.items() if v == "accept" and f != x.get("author_family")}
    accepted = [s["id"] for s in steps if accepting(s)]
    families = accepting(target)
    openpr = state["open_pull_requests"]

    rows = [
        ("T", "Steps proved in Lean", 30, Q(len(done)), f"{len(done)} of 30"),
        ("E", "Target theorem proved in Lean", 15,
         Q(15 if is_proved([target["theorem"]] if target["theorem"] else []) else 0), ""),
        ("S1", "Target file compiles", 2, Q(2 if st.get("compiled") else 0), ""),
        ("S2", "At most 60 definitions and 600 lines", 3,
         Q(3 if st and st["definitions"] <= 60 and st["lines"] <= 600 else 0),
         f"{st['definitions']} definitions, {st['lines']} lines" if st else ""),
        ("S3", "Docstring and dictionary entry for each", 2,
         Q(2 if st and not st["undocumented"] else 0), ""),
        ("S4", "At least eight tests of the definitions", 3,
         Q(min(st.get("tests", 0), 8) * 3, 8), f"{st.get('tests', 0)} tests"),
        ("V1", "Clean build from pinned sources", 4, Q(4 if receipt.get("clean_build") else 0), ""),
        ("V2", "Axiom audit", 3, Q(3 if receipt.get("axiom_audit") else 0), ""),
        ("V3", "Second kernel", 3, Q(3 if receipt.get("second_kernel") else 0), ""),
        ("A1", "Article compiles", 3, Q(3 if built else 0), ""),
        ("A2", "Each step stated once", 4, Q(4 * len(once), 30), f"{len(once)} of 30"),
        ("A3", "Generated status table", 2,
         Q(2 if "\\input{status_table}" in tex and (PAPER / "status_table.tex").exists() else 0), ""),
        ("A4", "At most 30 pages", 2, Q(2 if built and build["pages"] <= 30 else 0),
         f"{build['pages']} pages" if built else ""),
        ("A5", "Reader without context answers 90%", 4,
         Q(4 if cold.get("tex") == sha(tex_path) and cold and cold["correct"] >= Q(9, 10) * cold["questions"] else 0), ""),
        ("O1", "At most ten open pull requests", 3, min(Q(3), max(Q(0), Q(3 * (100 - openpr), 90))),
         f"{openpr} open on {state['date']}"),
        ("O2", "Front page of at most 60 lines, no dead links", 2,
         Q(2 if lines <= 60 and not dead else 0), f"{lines} lines, {len(dead)} dead links"),
        ("O3", "Research directories marked", 3, Q(3 * len(marked), max(1, len(research))),
         f"{len(marked)} of {len(research)}"),
        ("O4", "One Lean project", 2, Q(2 if len(toolchains) == 1 else 0), f"{len(toolchains)} projects"),
        ("R1", "Steps accepted by another model family", 5, Q(5 * len(accepted), 30), f"{len(accepted)} of 30"),
        ("R2", "Target statement accepted by two other families", 3, Q(min(3, 3 * len(families) // 2)), ""),
        ("R3", "No open objection", 2,
         Q(2 if reviews and all(r["verdict"] == "accept" or r.get("resolved") for r in reviews) else 0), ""),
    ]
    return claims, rows, set(done), set(accepted)


def render(claims, rows, done, accepted):
    total = sum(r[3] for r in rows)
    md = ["# Referee-readiness score", "", f"**{float(total):.2f} / 100.** Written by `score.py`; see [README.md](README.md).", "",
          "| | Criterion | Points | Earned | |", "|---|---|---:|---:|---|"]
    md += [f"| {k} | {name} | {top} | {float(got):.2f} | {note} |" for k, name, top, got, note in rows]
    md += ["", "| Step | | In Lean | Reviewed |", "|---|---|---|---|"]
    md += [f"| {s['id']} | {s['title']} | {'yes' if s['id'] in done else 'no'} | {'yes' if s['id'] in accepted else 'no'} |"
           for s in claims["steps"]]
    tex = ["% Written by score.py.", "\\begin{tabular}{rlll>{\\raggedright\\arraybackslash}p{46mm}}", "\\hline",
           "Step & Title & Written proof & Lean proof & Ledger entries \\\\", "\\hline"]
    for s in claims["steps"]:
        tex.append(f"{s['id']} & {s['title']} & {s.get('written', 'yes')} & {'yes' if s['id'] in done else 'not yet'} & {', '.join(s['gates'])} \\\\")
    tex += ["\\hline", "\\end{tabular}"]
    return {PAPER / "STATUS.md": "\n".join(md) + "\n", PAPER / "status_table.tex": "\n".join(tex) + "\n"}, total


def main():
    claims, rows, done, accepted = compute("--live" in sys.argv)
    assert sum(r[2] for r in rows) == 100 and len(claims["steps"]) == 30
    files, _ = render(claims, rows, done, accepted)
    if "--check" in sys.argv:
        stale = [p.name for p, t in files.items() if not p.exists() or p.read_text() != t]
        sys.exit(f"stale: {', '.join(stale)}" if stale else 0)
    for p, t in files.items():
        p.write_text(t)
    # The table is an input of the article, so recompute once it exists.
    claims, rows, done, accepted = compute()
    files, total = render(claims, rows, done, accepted)
    for p, t in files.items():
        p.write_text(t)
    print(f"{float(total):.2f}")


if __name__ == "__main__":
    main()
