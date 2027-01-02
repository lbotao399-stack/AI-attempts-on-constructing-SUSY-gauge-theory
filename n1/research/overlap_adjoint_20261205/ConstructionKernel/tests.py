"""Negative controls on the score, pins and dependency graph. No checkout edits."""
from pathlib import Path
import runpy
import tempfile
from fractions import Fraction

HERE = Path(__file__).resolve().parent
score = runpy.run_path(str(HERE / "score.py"))
verify = runpy.run_path(str(HERE / "verify.py"))


def rejects(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise RuntimeError("negative control passed unexpectedly")


weights, clauses, baseline = score["population"]()
calculate = score["calculate"]
empty = set()
if calculate(weights, clauses, baseline, empty, empty)[1] != Fraction(53, 24):
    raise RuntimeError("baseline")
reviewed = score["scope"](clauses)
complete = set(score["CONNECTED"])
for g in reviewed:
    baseline[g].update(reviewed[g])
if "B02" in reviewed or "B03" in complete or reviewed["B03"] != {1, 3, 4}:
    raise RuntimeError("reflection defect or Wilson construction overcounted")
rejects(calculate, weights, clauses, baseline, complete, complete | {"B03"})
rejects(calculate, weights, clauses, baseline, complete, complete | {"B02"})
if "B06" not in complete or reviewed["B06"] != {1, 2, 3}:
    raise RuntimeError("fixed thermal period needs its own proof")
rejects(calculate, weights, clauses, {**baseline, "B06": {1, 3}}, complete, complete)
if "B07" in complete or reviewed["B07"] != {1, 3, 4}:
    raise RuntimeError("limit of the negative part gives no positivity")
rejects(calculate, weights, clauses, baseline, complete, complete | {"B07"})
if "C11" in complete or reviewed["C11"] != {1, 3}:
    raise RuntimeError("the chart does not prove uniform all-scale integration")
rejects(calculate, weights, clauses, baseline, complete | {"C11"}, complete)
rejects(calculate, weights, clauses, baseline, complete, complete | {"C11"})
if "C07" in complete or reviewed["C07"] != {1, 3}:
    raise RuntimeError("the two-anchor estimate does not supply decay between anchors")
rejects(calculate, weights, clauses, baseline, complete | {"C07"}, complete)
rejects(calculate, weights, clauses, baseline, complete, complete | {"C07"})
if "C04" not in complete or reviewed["C04"] != {1, 2, 3}:
    raise RuntimeError("source polynomial, zero modes and common domain")
for missed in (1, 2, 3):
    rejects(calculate, weights, clauses, {**baseline, "C04": {1, 2, 3} - {missed}}, complete, complete)
if "C05" not in complete or reviewed["C05"] != {1, 2, 3}:
    raise RuntimeError("one-step blocking")
rejects(calculate, weights, clauses, {**baseline, "C05": {1, 2}}, complete, complete)
if "C06" not in complete or reviewed["C06"] != {1, 2, 3}:
    raise RuntimeError("repeated blocking")
rejects(calculate, weights, clauses, {**baseline, "C06": {1, 2}}, complete, complete)
if "C03" not in complete or reviewed["C03"] != {1, 2, 3}:
    raise RuntimeError("the trace identity does not bound the rooted sum")
rejects(calculate, weights, clauses, {**baseline, "C03": {2}}, complete, complete)
rejects(calculate, weights, clauses, {**baseline, "C03": {1, 3}}, complete, complete)
if "C02" not in complete or reviewed["C02"] != {1, 2}:
    raise RuntimeError("marked trace ideals and separation")
rejects(calculate, weights, clauses, {**baseline, "C02": {1}}, complete, complete)
if "C01" not in complete or reviewed["C01"] != {1, 2, 3}:
    raise RuntimeError("full physical first inverse")
rejects(calculate, weights, clauses, {**baseline, "C01": {1, 3}}, complete, complete)
if "C10" not in complete or reviewed["C10"] != {1, 2, 3}:
    raise RuntimeError("complete joint density")
rejects(calculate, weights, clauses, {**baseline, "C10": {1, 2}}, complete, complete)
if "C08" not in complete or reviewed["C08"] != {1, 2, 3}:
    raise RuntimeError("auxiliary mass endpoint")
rejects(calculate, weights, clauses, {**baseline, "C08": {1, 3}}, complete, complete)
if "A09" in complete or "A09" not in score["COMPONENTS"]:
    raise RuntimeError("missing nonzero-flux comparison")
rejects(calculate, weights, clauses, baseline, complete, complete | {"A09"})
if calculate(weights, clauses, baseline, complete, complete)[1] != Fraction(2263, 120):
    raise RuntimeError("finite scope")
rejects(calculate, weights, clauses, baseline, empty, {"A01"})
rejects(calculate, weights, clauses, baseline, complete, {"E15.2"})
rejects(calculate, weights, clauses, {**baseline, "A01": {1}}, complete, complete)
rejects(calculate, weights, clauses, {**baseline, "A01": {1, 2, 3}}, complete, complete)
if calculate(weights, clauses, clauses, weights, weights)[1] != 80:
    raise RuntimeError("the final 20 points cannot follow from a tally")
with tempfile.TemporaryDirectory() as temp:
    fake = Path(temp) / "sources.json"
    fake.write_bytes((HERE / "sources.json").read_bytes() + b" ")
    rejects(verify["checked"], fake, verify["LOCK"])
    fake.write_bytes((HERE / "Replay.lean").read_bytes() + b" ")
    rejects(verify["checked"], fake, verify["REPLAY"])
print("PASS baseline, connected scope, all-gates ceiling, twenty-four invalid scope cases and two modified inputs")
