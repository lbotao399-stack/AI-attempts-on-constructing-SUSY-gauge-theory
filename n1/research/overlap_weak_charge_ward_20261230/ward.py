"""Reconstruct causal Ward actions from weak charge convergence on local vectors."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_translation_core_20261230"
SCRIPT = "18ccd94752b22bab74330559e551dc747b3aca11ca9c97e3a69b3f694c30a9b1"
PINS = "ea23c74d41c5f650097b1651ad87f97b9c940ce689af98645fc378f7979971fe"
LIST = "ea90b99210a11482d542e2b42d5e65ce0a9b0196456e08f4c8bdeebaf0daf85f"
CLAIMS = {
    "WkClaim": "28954c8668618dc7f271bb86e6335c36de5c856d92dff384c3bae7d06a1ae05b",
    "WkTarget": "54ff7ccc9fe6c23b428e3e214e08c4877cd3046b304e8571160d13001780f506",
    "WkOrderClaim": "2652670271eb9292a3b54a63aa02e15c4b8403b93a0fd8dbf84a76987cd9376a",
    "WkSharp": "655500a6ff92e473240ad5a69b0cfe50c9214bb998b306ebe03b8dca8cd16ab0",
}
RESULTS = {
    "WeakWard.ward": "WeakWard.Claim",
    "WeakWard.specialize": "WeakWard.Specialize",
    "WeakWard.ordered": "WeakWard.Ordered",
    "WeakWard.vacuum": "WeakWard.VacuumCriterion",
    "WeakWard.restore": "WeakWard.Reduced",
    "WeakWard.gap": "WeakWard.Gap",
    "WeakWard.sharp": "WeakWard.ReducedSharp",
}


def compare_fields(texts, require):
    before = texts["CoreSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    after = texts["WkSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    require(before.count("Outer T → OneWard T") == 1, "localized Ward input")
    require(after == before.replace("Outer T → OneWard T", "LocalCore.Outer T → Inputs T"),
            "unchanged sharp conclusion")


def prepare():
    script = PREVIOUS / "core.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed core verifier")
    base = runpy.run_path(str(script))["prepare"]()
    extend = runpy.run_path(str(HERE.parent / "overlap_spinor_trace_recovery_20261230" / "spin.py"))["extend"]
    out = extend(base, HERE, "WkEnd", "CoreEnd", "WeakWard", LIST, CLAIMS, RESULTS, (30, 57))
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
    print("PASS. Thirty-three statement modules rebuilt apart. Conditional on the retained fields, norm totality and weak charge limits.")


if __name__ == "__main__":
    main()
