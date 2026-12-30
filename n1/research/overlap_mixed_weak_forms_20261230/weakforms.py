"""Kernel replay of vacuum separation and domain preservation for the weak field commutant."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_local_commutant_20261230"
SCRIPT = "174e51a7472f5ae069ee25df240c00e4e2a248f3ca4a6d2781e5e012aebe75a0"
PINS = "ced61767dc22f2e84061e8305f80104c9612f64b28737996844bc6728adce4eb"
LIST = "473999beed64d4eca062b0d243f6c8dad070dfd42b70455f1a16c58935d7c643"
CLAIMS = {
    "AmClaim": "eb99f95e34c849d39264dc58eecc1b263b16d7c69d723440fea49ad34ee6f357",
}
RESULTS = {
    "MixedVacuum.identify": "MixedVacuum.Identification",
    "MixedVacuum.separating": "MixedVacuum.Separating",
}


def prepare():
    script = PREVIOUS / "commutant.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    extend = runpy.run_path(str(HERE.parent / "overlap_spinor_trace_recovery_20261230" / "spin.py"))["extend"]
    return extend(base, HERE, "AmEnd", "IrEnd", "MixedVacuum", LIST, CLAIMS, RESULTS, (16, 38))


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
    print("PASS. 40 statement modules rebuilt apart. The weak commutant results use the five properties in Seed. Vacuum uniqueness is not assumed.")


if __name__ == "__main__":
    main()
