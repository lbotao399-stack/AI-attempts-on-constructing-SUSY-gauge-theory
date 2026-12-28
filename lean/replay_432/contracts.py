"""Emit a single unmodified client for both Lean builds of the ten public corollaries."""
from pathlib import Path
from hashlib import sha256

ROOT = Path(__file__).resolve().parents[2] / "n1/research/mass_gap_formal_20261227/LocalBounds"
TARGETS = {
    "A2Gap": ("translations", "stress cons cyclic locality ward T unit mul strong motion field"),
    "Master": ("fields", "B₀ agree stress cons cyclic locality ward ν k embed null I link norm comp meas dual T motion field p₀ transitive base"),
    "SpinGap": ("spin", "B₀ agree stress cons cyclic locality ward I link norm T motion field"),
    "SpinPhysical": ("motion", "action stress cons cyclic locality ward I link norm T unit mul strong motion field"),
    "JointChart": ("joint_chart", "action stress cons cyclic locality ward T unit mul strong motion field"),
}
CHECKSUM = "2d269fd73e2db66f2afd9c2368c3bace49971b1f58556ffee9d1e96e1d55bd9c"


def client(root):
    lines = ["import Lean", "import LocalBounds.A2Gap", ""]
    targets = []
    for mod, (tag, tail) in TARGETS.items():
        code = (root / (mod + ".lean")).read_text(encoding="utf-8")
        start = code.index("noncomputable section")
        lines.append(code[start:code.index("theorem ", start)].rstrip())
        for prefix in ("from_", "gap_of_"):
            name = prefix + tag
            targets.append(name)
            k = code.index("theorem Compose." + name + " ")
            decl = code[k:code.index(" := by", k)]
            args = "W g φ C q M o hk a encode read F same test raw " + tail
            if prefix == "gap_of_":
                args += " Z₁ v Y hv ordinary strict"
            lines.extend(["", decl.replace("theorem Compose.", "theorem ReplayClient.", 1)
                          + " := by", "  exact Compose." + name + " " + args])
        lines.extend(["end XuGap", "end", ""])
    lines.extend(["open Lean", "", "set_option maxHeartbeats 0 in", "run_cmd do",
                  "  let pairs : List (Name × Name) := ["])
    lines.append(",\n".join(f"    (``XuGap.Compose.{n}, ``XuGap.ReplayClient.{n})" for n in targets))
    lines.append("""  ]
  for (n, m) in pairs do
    let actual ← getConstInfo n
    let test ← getConstInfo m
    let levels := actual.levelParams.map Level.param
    unless test.levelParams.length == levels.length &&
        (test.type.instantiateLevelParams test.levelParams levels) == actual.type do
      throwError "type mismatch for {n}"
    let ax ← collectAxioms m
    for a in ax do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom {a} in {m}"
    IO.println s!"PASS {n}"
""")
    return "\n".join(lines)


if __name__ == "__main__":
    source = client(ROOT)
    if sha256(source.encode()).hexdigest() != CHECKSUM:
        raise SystemExit("interface changed")
    print(source, end="")
