"""Use the pinned GoT kernel replay algorithm on the local dependency closure."""

from pathlib import Path
from hashlib import sha256

PREFIX = "XuGap.LocalIndex."
START = """import Lean
/-! Replay the integer transport criterion and every named local declaration.
The builder reads the pinned GoT Replay.lean. Its algorithm for replaying
a closure into an empty Lean kernel environment is unchanged. -/

"""
HEADER = """def theoremName := `XuGap.LocalIndex.full
def entry := `XuGap.TransportAll
def statement := `XuGap.LocalIndex.FullClaim
"""
ORIGINS = """  let count := (s.modules.toList.filter verified.contains).length
  unless count == verified.size do refuse "module count mismatch"
  let mut roots := []
  for line in ← IO.FS.lines roster do
    let [m, kind, name] := line.splitOn " " | refuse "malformed root"
    let n := name.toName
    unless s.origin[n]? == some m.toName do refuse s!"wrong origin of {n}"
    let some c := s.info[n]? | refuse s!"missing {n}"
    match kind, c with
    | "theorem", .thmInfo _ | "def", .defnInfo _ | "structure", .inductInfo _ => pure ()
    | _, _ => refuse s!"wrong declaration kind of {n}"
    roots := n :: roots
  unless roots.contains theoremName && roots.contains statement do refuse "missing claim or proof"
  let some claim := s.info[statement]? | refuse "missing claim"
  unless (claim matches .defnInfo _) && claim.levelParams.isEmpty && claim.type == mkSort .zero do
    refuse "the claim must be a proposition with no extra parameters"
"""
CHECK = """  IO.println s!"PASS {theoremName} : {statement}, {roots.length} checked declarations"
  return 0
"""


def program(pins):
    raw = pins.DRIVER.read_bytes()
    pins.check(sha256(raw).hexdigest() == pins.DRIVER_SHA, "replay source")
    text = raw.decode()

    def replace(left, right, body):
        nonlocal text
        pins.check(text.count(left) == 1 and text.count(right) == 1, (left, right))
        i, j = text.index(left), text.index(right)
        pins.check(i < j, "wrong order")
        text = text[:i] + body + text[j:]

    def once(old, new):
        nonlocal text
        pins.check(text.count(old) == 1, old)
        text = text.replace(old, new)

    replace("import Lean\n", "/- From here to", START)
    replace("def theoremName :=", "def allowed :=", HEADER)
    once("stage :: apart :: list", "stage :: roster :: list")
    once("    if statementModules.contains m then return file apart\n", "")
    replace("  -- the statement:", "  -- the theorem", ORIGINS)
    once("closure s.info (theoremName :: literals)", "closure s.info (roots ++ literals)")
    once("  return 0\n", CHECK)
    return text.encode()


def run(pins, ward, data, stage, libs):
    check = pins.check
    replay = program(pins)
    queries = sorted(data.owners)
    roster = "".join(f"XuGap.{data.owners[n]} {data.kinds[n]} {n}\n" for n in queries)
    modules = "".join(pins.module(m) + "\n" for m in sorted(data.raw))
    for name, raw in [("Replay.lean", replay), ("roots.txt", roster.encode()),
                      ("modules.txt", modules.encode())]:
        (stage / name).write_bytes(raw)
    core = Path(ward.run(ward.PROJECT, "lean", "--print-prefix")) / "lib" / "lean"
    print("Replaying kernel, driver", sha256(replay).hexdigest(), flush=True)
    out = ward.run(stage, "lean", "--run", "Replay.lean", str(stage),
                   "roots.txt", "modules.txt", str(core), *libs)
    print(out, flush=True)
    (stage / "kernel.log").write_text(out + "\n")
    check(f"replay: {len(data.raw)} project modules," in out and
          f"PASS {PREFIX}full : {PREFIX}FullClaim, {len(queries)} checked declarations" in out,
          "kernel output")
