"""Verify every local research input against the exact merged tree."""
import re
from pathlib import Path
from subprocess import check_output

base = "c26ffd1ab7b04d2df1a0c359c62a289902d50b93"
here = Path(__file__).resolve().parent
out = here.parents[1] / "overlap_adjoint_20261205"


def git(*args):
    return check_output(["git", *args], cwd=here)


root = Path(git("rev-parse", "--show-toplevel").decode().strip())
inputs = {here.parent/"check.py", here.parent/"check_quartet.py",
          here.parent/"Quartet.lean", here.parent/"OppositeWeyl.lean",
          root/"n1/milestones/catalog.md",
          root/"n1/milestones/obstructions.md"}
inputs.update((here.parent/"independent_rows").glob("*.*"))
for name in ("order_dec26", "complete_breaking_dec26", "breaking_normalization_dec26",
             "field_equations_dec26", "marked_identity_dec26", "running_witness_dec25",
             "window_border_dec25"):
    inputs.add(out / ("check_overlap_"+name+".py"))
for path in sorted(here.glob("*.md")):
    note = path.read_text()
    if note.count("$$")%2 or note.count("$")%2:
        raise ValueError(path)
    for href in re.findall(r"\]\(([^)]+)\)",note):
        if href.startswith("https://"):
            continue
        source = (here/href.split("#",1)[0]).resolve(strict=True)
        if source.parent != here:
            inputs.add(source)
for f in sorted(inputs):
    rel = f.relative_to(root).as_posix()
    spec = base+":"+rel
    if git("show",spec) != f.read_bytes():
        raise ValueError("changed "+rel)
    print(git("rev-parse",spec).decode().strip(),rel)
print("PASS", len(inputs), "merged input blobs", base)
