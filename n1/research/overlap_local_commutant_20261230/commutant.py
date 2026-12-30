"""Kernel replay of irreducibility with weak single-field commutation on a local core."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_spacetime_mixing_20261230"
SCRIPT = "9ef199b18f8826e1f278e93c453d8562c2b11d75364db4dbf2a650e616dccb04"
PINS = "948f53f5bd415ae20f0cf52a955330448247e09e5ae1c6709cc14b22c1d38a23"
LIST = "2b9989c234019bded838658d309c1900cf4a4471d7f1d79cc57dc64fe1cb11e1"
CLAIMS = {
    "IrClaim": "6312c0334f4fde59ad149b6980ba14fe088fef8acf6b000c1f84293e60e8f5c0",
    "IrFields": "93320023f4d9c032d8fc5e3fdc6a0cfb8f3c21945a0491352579ba6aebf4e1ed",
}
RESULTS = {
    "LocalCommutant.opposite": "LocalCommutant.Opposite",
    "LocalCommutant.invariant": "LocalCommutant.Invariance",
    "LocalCommutant.scalar": "LocalCommutant.Claim",
    "LocalCommutant.single": "LocalCommutant.SingleClaim",
}


def prepare():
    script = PREVIOUS / "mixing.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    extend = runpy.run_path(str(HERE.parent / "overlap_spinor_trace_recovery_20261230" / "spin.py"))["extend"]
    return extend(base, HERE, "IrEnd", "MixEnd", "LocalCommutant", LIST, CLAIMS, RESULTS, (14, 37))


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
    print("PASS. 39 statement modules rebuilt apart. Sector irreducibility is conditional on SYM. Opposite only needs a forward spectrum.")


if __name__ == "__main__":
    main()
