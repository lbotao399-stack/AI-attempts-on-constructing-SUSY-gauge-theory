"""Reconstruct vacuum invariance, vacuum annihilation and mirror nonvanishing."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_spinor_trace_recovery_20261230"
SCRIPT = "cdd555cfcc5682e871e264bca8ac3ea25835d77319bf9e12c765d49d5e372193"
PINS = "c3294cd09a7b2f9209f52b14de5c3fe7acab9ad071fcbce14d06e70b609e1ea6"
LIST = "c6f2b50a86093a6f7f5f4d6918763ba086db9c2f5b0b29294f088ab428ce28b5"
CLAIMS = {
    "VacuumClaim": "e1a62c7eba7ff805bd709cddf26c5b6cfa84444a587206d31142151e205c9787",
    "MirrorClaim": "1b67538d84936a535af728d5da151d4d98a6726c2bde216172806f9182e5efe2",
    "VacuumReduced": "2f15bfd8343f02b3498c4d1ce51540ba51c78cc6dd910d0ea22b4e82a1100247",
    "VacuumSharp": "68a3c108eea281e4f6606fb26b4e2a055b30807d05621f522c62ccaf8d06d06d",
}
RESULTS = {
    "VacuumBalance.vacuum": "VacuumBalance.Claim",
    "VacuumBalance.mirror": "VacuumBalance.MirrorClaim",
    "VacuumBalance.restore": "VacuumBalance.Reduced",
    "VacuumBalance.gap": "VacuumBalance.Gap",
    "VacuumBalance.sharp": "VacuumBalance.ReducedSharp",
}


def compare_fields(texts, require):
    """The new input structures use the original field types unchanged."""
    def fields(name, mod, stop):
        s = texts[mod].decode().split(f"structure {name} (T : Theory) : Prop where\n")[1]
        body = re.sub(r"/-.*?-/", "", s.split(stop)[0], flags=re.S)
        rows = [part.strip() for part in re.split(r"\n(?=  \S)", body) if part.strip()]
        types = {r.split()[0]: " ".join(r.split()) for r in rows}
        require(len(types) == len(rows), "repeated field")
        return types

    original = fields("SYM", "GoT.Defs", "def MassGap")
    seed = fields("Seed", "StressClaim", "def Ward")
    dual = fields("AdjointData", "MirrorClaim", "def MirrorClaim")
    core = fields("Core", "VacuumReduced", "structure Outer")
    outer = fields("Outer", "VacuumReduced", "def Reduced")
    removed = {"J_dim", "Θ_dim", "Θ_conserved", "stress_charge", "trace", "trace_mirror", "Θ_symm",
               "vacuum_lor", "charge_vacuum", "Fb_ne"}
    require((len(seed), len(core), len(outer), len(dual)) == (15, 9, 25, 2), "field counts")
    require(seed | core | outer == {k: v for k, v in original.items() if k not in removed},
            "the 49 retained fields")
    require(dual == {k: original[k] for k in ("field_star", "φ_star")}, "adjoint data")
    before = texts["TraceSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    after = texts["VacuumSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    require(after == before, "sharp conclusion")


def prepare():
    script = PREVIOUS / "spin.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed spinor verifier")
    prior = runpy.run_path(str(script))
    out = prior["extend"](prior["prepare"](), HERE, "VacuumEnd", "TraceEnd", "VacuumBalance",
                          LIST, CLAIMS, RESULTS, (17, 45))
    compare_fields(out[2], out[0]["require"])
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--library", type=Path, action="append", default=[])
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--replay-only", type=Path, help="check supplied objects and recompile the statement files apart")
    args = parser.parse_args()
    prev, api, texts, deps, driver = prepare()
    require, path_of = prev["require"], prev["path_of"]
    require(args.jobs >= 1, "positive worker count required")
    if args.sources_only:
        return
    lean, libs = api["compiler"](args.lean), api["libraries"](args.library)
    for lib in libs:
        for m in texts:
            require(not (lib / path_of(m).with_suffix(".olean")).exists(), f"shadow {m}")
    with tempfile.TemporaryDirectory() as scratch:
        stage = Path(scratch)
        if args.replay_only:
            stage = args.replay_only.resolve()
            for m, data in texts.items():
                path = stage / path_of(m)
                require(path.read_bytes() == data and path.with_suffix(".olean").is_file(), m)
            print("Supplied proof objects. This option does not claim a fresh build.", flush=True)
        else:
            api["compile_all"](lean, libs, stage, texts, deps, args.jobs)
        api["replay"](lean, libs, stage, texts, driver)
    print("PASS. Eighteen statement modules rebuilt apart. Conditional on the retained fields and OneWard.")


if __name__ == "__main__":
    main()
