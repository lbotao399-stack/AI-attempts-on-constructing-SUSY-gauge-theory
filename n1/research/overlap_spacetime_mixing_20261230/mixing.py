"""Kernel replay of spacetime mixing and weak clustering for compact field polynomials."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_weak_charge_ward_20261230"
SCRIPT = "4baf51a0b4a2378944f6946cf9eabd35417c0223170abf5c5bbabd2100aff014"
PINS = "8c528d95e269187fa96064ac52c767970f80adbbef8bd06a41c12aafe73fccd1"
LIST = "798482506af0432438d4c5fd05fe4aa0ed022f07f50a3268912cd9f0f76ac5ec"
CLAIMS = {
    "MixClaim": "415baa545e4949c190e57bb72f8e7fd78841760dc12edd694bfecea3c955390b",
    "MixLocal": "77cfbc02c1aed5e90ed8c3009e0c2d65d4a00a31de2d62d0de9d6ffaded634d8",
    "MixPure": "c367fd9ffa381d3afe58606aca86b38152c336ce44312069f7280e0a662ff44c",
    "MixReduced": "4b9622ef43d1f2b08224b37d028104b4269d5f4954a9c15bceeda33d0135e497",
}
RESULTS = {
    "SpacetimeMixing.criterion": "SpacetimeMixing.Criterion",
    "SpacetimeMixing.local_cluster": "SpacetimeMixing.LocalClaim",
    "SpacetimeMixing.spatial": "SpacetimeMixing.SpatialClaim",
    "SpacetimeMixing.reduced": "SpacetimeMixing.ReducedClaim",
}


def prepare():
    script = PREVIOUS / "ward.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    extend = runpy.run_path(str(HERE.parent / "overlap_spinor_trace_recovery_20261230" / "spin.py"))["extend"]
    return extend(base, HERE, "MixEnd", "WkEnd", "SpacetimeMixing", LIST, CLAIMS, RESULTS, (40, 98))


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
    print("PASS. 37 statement modules rebuilt apart. The vacuum criterion is representation theoretic. The polynomial conclusions require the specified sector hypotheses.")


if __name__ == "__main__":
    main()
