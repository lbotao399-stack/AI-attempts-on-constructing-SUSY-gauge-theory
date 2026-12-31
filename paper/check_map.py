#!/usr/bin/env python3
"""Check the article and theorem links against the current source and receipt."""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from score import compute


def check(text, claims, done):
    steps = claims["steps"]
    lines = (HERE / "main.tex").read_text().splitlines()
    rows = re.findall(r"^\| \[(\d\d)\]\(main\.tex#L(\d+)\) \| ([^|]+) \| (.+) \|$", text, re.M)
    ids = [s["id"] for s in steps]
    if ids != [n for n, _, _, _ in rows] or ids != [f"{i:02}" for i in range(1, 31)]:
        raise ValueError("expected one source-map row per step, in article order")
    linked = 0
    for (n, line, proof, _), item in zip(rows, steps):
        k = int(line)
        if not 1 <= k <= len(lines) or not lines[k-1].startswith(r"\step{" + n + "}"):
            raise ValueError(f"Step {n} moved in main.tex")
        info = item["lean"]
        if not info:
            if proof != "—":
                raise ValueError(f"Step {n} has no named theorem")
            continue
        path = "../formal/overlay/" + info["module"].replace(".", "/") + ".lean"
        src = (HERE / path).read_text().splitlines()
        label = "Checked" if n in done else "Port"
        thm = info["theorems"][0].split(".")[-1]
        indices = [i for i, s in enumerate(src, 1) if re.match(r"^theorem " + re.escape(thm) + r"\b", s)]
        if len(indices) != 1 or proof != f"[{label}]({path}#L{indices[0]})":
            raise ValueError(f"Step {n} requires {label} at {path}, theorem {thm}")
        linked += 1
    for path, start, stop in re.findall(r"\]\(([^)#]+\.(?:tex|lean))#L(\d+)(?:-L(\d+))?\)", text):
        size = len((HERE / path).read_text().splitlines())
        if not 1 <= int(start) <= int(stop or start) <= size:
            raise ValueError(f"bad source range in {path}")
    return len(rows), linked, len(done)


def dictionary():
    """Check every glossary link against the declaration on the referenced line.

    The statement audit in formal/receipt.py separately derives the complete
    set of required names from the compiled definition in the kernel.
    """
    rows = [s for s in (HERE / "dictionary.md").read_text().splitlines() if s.startswith("| `")]
    seen = set()
    for row in rows:
        m = re.fullmatch(r"\| `([\w.]+)` \| [^|]+ \| \[(\w+) (\d+)\]"
                         r"\(\.\./formal/overlay/Paper/\2\.lean#L\3\) \|", row)
        if m is None:
            raise ValueError(f"malformed dictionary entry: {row}")
        name, module, line = m.groups()
        path = HERE.parent / "formal/overlay/Paper" / f"{module}.lean"
        lines = path.read_text().splitlines()
        decl = rf"^(?:noncomputable )?(?:structure|def|abbrev|inductive) {re.escape(name)}\b"
        if name in seen or not 1 <= int(line) <= len(lines) or not re.match(decl, lines[int(line)-1]):
            raise ValueError(f"check dictionary entry for {name} at {path}:{line}")
        seen.add(name)
    from score import load
    count = load(HERE.parent / "formal/receipt.json", {}).get("statement", {}).get("definitions")
    if not seen or count is not None and len(seen) != count:
        raise ValueError("dictionary size differs from the audited statement")
    print(f"Matched {len(seen)} definitions to the named lines in Lean.")


if __name__ == "__main__":
    dictionary()
    claims, _, done, _ = compute()
    total, linked, checked = check((HERE / "SOURCE-MAP.md").read_text(), claims, done)
    print(f"{total} article statements, {linked} named Lean links, {checked} in the current receipt")
