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


if __name__ == "__main__":
    claims, _, done, _ = compute()
    total, linked, checked = check((HERE / "SOURCE-MAP.md").read_text(), claims, done)
    print(f"{total} article statements, {linked} named Lean links, {checked} in the current receipt")
