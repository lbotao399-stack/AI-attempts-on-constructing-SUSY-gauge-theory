"""Pin upstream Markdown, Lean and finite checker dependencies to one Git tree."""
import re
import subprocess
from pathlib import Path

BASE = "c26ffd1ab7b04d2df1a0c359c62a289902d50b93"
here = Path(__file__).resolve().parent


def git(*args):
    return subprocess.check_output(["git", *args], cwd=here)


root = Path(git("rev-parse", "--show-toplevel").decode().strip())
proof = here.parents[1] / "overlap_adjoint_20261205"
files = {here.parent / p for p in ("README.md", "OppositeWeyl.lean", "check.py", "quartet.md")}
for p in ("README.md", "catalog.md", "workflow.md", "obstructions.md", "ledger.json", "spectral_sources_1_11.md"):
    files.add(root / "n1/milestones" / p)
for p in ("window_border_dec25", "running_witness_dec25", "order_dec26", "occupied_words_dec24"):
    files.add(proof / ("check_overlap_" + p + ".py"))
for doc in here.glob("*.md"):
    content = doc.read_text()
    if content.count("$")%2 or content.count("$$")%2:
        raise ValueError(doc)
    for link in re.findall(r"\]\(([^)]+)\)", content):
        if link.startswith("https://"):
            continue
        path = (here/link.split("#", 1)[0]).resolve(strict=True)
        if path.parent != here:
            files.add(path)
print("Base", BASE, "tree", git("rev-parse", BASE+"^{tree}").decode().strip())
for name in sorted(files):
    path = name.relative_to(root)
    rev = BASE + ":" + str(path)
    if name.read_bytes() != git("show", rev):
        raise ValueError(rev)
    print(git("rev-parse", rev).decode().strip(), path)
print("Verified base files", len(files))
