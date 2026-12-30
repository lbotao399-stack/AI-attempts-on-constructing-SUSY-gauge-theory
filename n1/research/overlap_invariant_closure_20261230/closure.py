"""Kernel replay of the invariant polynomial closures and the ambient weak commutant."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_invariant_lift_20261230"
SCRIPT = "0eee17c6e2200f0ca579b3dc6f4ee9a4b7d3821262f36d7045016a18139eedb4"
PINS = "47c73a523fe7056f1003023baa0c0f5027ffbdb3e4a47eb4dc1138a2a0fd3ea6"
LIST = "88c86411d3fcd23b7d81998c056f2e8915b726451423c51c484f48de19441fb7"
CLAIMS = {
    "WtStmt": "bb21d314db188ab46ade91822e0b5f13a7a4acc3fd11cf08aaea1f826bd3ee3c",
    "WtFullClaim": "5c7a867f238c4ed7874bc65fb7d830ea4857841605c3498aeac190cf729d2b52",
}
RESULTS = {
    "InvariantClosure.closure_exact": "InvariantClosure.ClosureClaim",
    "InvariantClosure.image_exact": "InvariantClosure.RangeClaim",
    "InvariantClosure.full": "InvariantClosure.FullClaim",
}


def prepare():
    script = PREVIOUS / "lift.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    extend = runpy.run_path(str(HERE.parent / "overlap_spinor_trace_recovery_20261230" / "spin.py"))["extend"]
    return extend(base, HERE, "WtEnd", "VcEnd", "InvariantClosure", LIST, CLAIMS, RESULTS, (25, 61))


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
    print("PASS. 46 statement modules rebuilt apart. The two closures and the ambient algebra use Seed and Graded.")


if __name__ == "__main__":
    main()
