"""Kernel replay of isometric lifting and maximal abelianness on the invariant subspace."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_mixed_abelian_20261230"
SCRIPT = "26158a6e13215e004c1dd849d9ef3f74a9aa53ba87f010f3156d2cd5bb8a23f2"
PINS = "147d82ca9add714f57f3da2fec8f6f7868316b3aa9a7c606e07a43ef7c363ffd"
LIST = "06de302b74fa739984849e01c257cfaaeee028c69094e53dce89eaeef79a5815"
CLAIMS = {
    "VcStatements": "da25f81f73070b02f033d18aa6cdbbcc7d60428f410f3f5c7d40aa7060bbd738",
    "VcMaxClaim": "99d24a45a41ef50d8d94fe4aa5bd74aa595ec612aa6473c18d571d33c88a00c4",
}
RESULTS = {
    "VacuumCorner.isometry": "VacuumCorner.IsometryClaim",
    "VacuumCorner.algebra": "VacuumCorner.CornerAlgebra",
    "VacuumCorner.characterize": "VacuumCorner.Characterization",
    "VacuumCorner.bounded_compression": "VacuumCorner.BoundedCompression",
    "VacuumCorner.maximal": "VacuumCorner.Maximal",
    "VacuumCorner.generators": "VacuumCorner.GeneratorTest",
}


def prepare():
    script = PREVIOUS / "abelian.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    extend = runpy.run_path(str(HERE.parent / "overlap_spinor_trace_recovery_20261230" / "spin.py"))["extend"]
    return extend(base, HERE, "VcEnd", "AmFinal", "VacuumCorner", LIST, CLAIMS, RESULTS, (29, 65))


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
    print("PASS. 44 statement modules rebuilt apart. Isometric lifting uses Seed. The maximality and compressed generator inclusion also use Graded.")


if __name__ == "__main__":
    main()
