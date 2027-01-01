"""Check the exact sibling fields and binder lists against #2823."""

from hashlib import sha256
from pathlib import Path
import re


here = Path(__file__).resolve().parent
base = here.parent / "lattice_gap_index_root_20270101"
pin = (here / "INDEX.sha256").read_bytes()
if sha256(pin).hexdigest() != "d636ae52522aa0721fe4f513a55a098aa41ccb343a52f266d9370eee99e13a43":
    raise ValueError("IndexRoot lock changed")
for row in pin.decode().splitlines():
    h, path = row.split()
    if path.endswith(".lean") and sha256((base / path).read_bytes()).hexdigest() != h:
        raise ValueError(f"IndexRoot source changed {path}")


def fields(data, prefix):
    m = data.index(f"structure {prefix}Data ")
    end = data.index("variable {P : Programme}", m)
    return data[m:end].strip()


def signatures(data, suffix):
    lines = re.findall(r"^theorem (final_of_\w+" + suffix + r") (.*? : Final) :=", data,
                       re.MULTILINE | re.DOTALL)
    if len(lines) != 4 or len(dict(lines)) != 4:
        raise ValueError("expected four distinct consumers")
    return dict(lines)


def labels(text):
    for name in ("Data", "Open", "Zero"):
        text = text.replace("Turn" + name, "Flow" + name)
    return text


old = fields((base / "IndexRoot/Inputs.lean").read_text(), "Turn")
key = "  turn : NullTwist.exteriorTest o.R0 D.G"
new = (here / "LevelRoot/Apply.lean").read_text()
if old.count(key) != 1 or fields(new, "Flow") != labels(old.replace(
        key, "  columns : LevelFlow.Supplied o.R0")):
    raise ValueError("fields differ outside the designated condition")
print("PASS same data except for turn supplied by columns")

bindings = signatures((base / "IndexRoot/Final.lean").read_text(), "_index")
if {k.replace("_index", "_flow"): labels(v) for k, v in bindings.items()} != signatures(new, "_flow"):
    raise ValueError("consumer binders changed")
print("PASS all four sets of binders including selectors and ordered data")
