"""Kernel replay of weak mixing to the invariant projection and the abelian weak commutant."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_mixed_weak_forms_20261230"
SCRIPT = "02e176fec49d8e255a54e0c344f5d0f11939e020fc86257832327c88322ee4b2"
PINS = "ff5cfb5b1b76d2388ecb91523af1cf634ccb6a4a074ca0a2181a71b23b591b98"
LIST = "9ff6580ba2448227dcdd537880392f41a52b5ed6c85aef3a17e0cf4820a6041b"
CLAIMS = {
    "AmLocality": "54a48bc2f45dcf3fba5646b275f9385a4b393155f20f958941725358e0105274",
    "AmCompSpec": "20d3f6f04172424cf958021c0eceb98e8cef4af7264d7cc699c00804249eb471",
}
RESULTS = {
    "MixedVacuum.abelian": "MixedVacuum.Abelian",
    "MixedVacuum.mixing": "MixedVacuum.ConditionalMixing",
    "MixedVacuum.compressed": "MixedVacuum.Compressed",
}


def prepare():
    script = PREVIOUS / "weakforms.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed parent verifier")
    base = runpy.run_path(str(script))["prepare"]()
    extend = runpy.run_path(str(HERE.parent / "overlap_spinor_trace_recovery_20261230" / "spin.py"))["extend"]
    return extend(base, HERE, "AmFinal", "AmEnd", "MixedVacuum", LIST, CLAIMS, RESULTS, (32, 76))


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
    print("PASS. 42 statement modules rebuilt apart. Abelianness and compression require Seed and Graded. The weak projection limit needs neither predicate.")


if __name__ == "__main__":
    main()
