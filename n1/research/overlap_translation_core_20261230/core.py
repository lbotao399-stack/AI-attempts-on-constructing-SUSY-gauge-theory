"""Upgrade norm cyclicity to simultaneous graph approximation by local words."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_spectrum_condition_20261230"
SCRIPT = "a8b13d08c985768375546856c9d3267a911177f6a9c6df7a1e59e67dee0ccfbf"
PINS = "6c3ded8df66395702b4f5a1a0c62dd3dd81887cf1052a1a45d38f1f2682a6036"
LIST = "976fefb0c9d79567a2924bbdd1d7f232a88ba4301ffec55ed8f0d24836fc16e5"
CLAIMS = {
    "CoreClaim": "202e48c97faac384f87332fbfb606d0eef7c684543b8b9772af61e959092404c",
    "CoreSeqClaim": "836de6fdc90cf12a9f02cbde3bf691c2204cb898c11e237098b8f021101f0add",
    "CoreReduced": "527f56cbdad9555ae36201a94388f44afe9e4b21842f31d6ef685911e9b7a245",
    "CoreSharp": "ca1572901223f76dfb2ca44f739c0c0b3469794ca586f0e32dabe2afac79934c",
}
RESULTS = {
    "LocalCore.joint": "LocalCore.Joint",
    "LocalCore.sequence": "LocalCore.SequenceClaim",
    "LocalCore.cyclic": "LocalCore.Cyclic",
    "LocalCore.restore": "LocalCore.Reduced",
    "LocalCore.gap": "LocalCore.Gap",
    "LocalCore.sharp": "LocalCore.ReducedSharp",
}


def compare_fields(texts, require):
    """Apart from norm totality the remaining fields keep the original types."""
    def fields(name, mod, stop):
        s = texts[mod].decode().split(f"structure {name} (T : Theory) : Prop where\n")[1]
        body = re.sub(r"/-.*?-/", "", s.split(stop)[0], flags=re.S)
        rows = [part.strip() for part in re.split(r"\n(?=  \S)", body) if part.strip()]
        types = {r.split()[0]: " ".join(r.split()) for r in rows}
        require(len(types) == len(rows), "repeated field")
        return types

    original = fields("SYM", "GoT.Defs", "def MassGap")
    seed = fields("Seed", "StressClaim", "def Ward")
    core = fields("Core", "VacuumReduced", "structure Outer")
    outer = fields("Outer", "CoreReduced", "def Reduced")
    require(outer.pop("total") == "total : Total T.U T.localVectors", "ordinary totality")
    removed = {"J_dim", "Θ_dim", "Θ_conserved", "stress_charge", "trace", "trace_mirror", "Θ_symm",
               "vacuum_lor", "charge_vacuum", "Fb_ne", "local_odd", "spectrum", "cyclic"}
    require((len(seed), len(core), len(outer)) == (15, 9, 22), "field counts")
    require(seed | core | outer == {k: v for k, v in original.items() if k not in removed},
            "the 46 retained fields")
    translations = fields("Translations", "CoreClaim", "def Cyclic")
    require(translations == {k: original[k] for k in ("vacuum_trans", "field_trans")},
            "translation hypotheses")
    before = texts["ConeSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    after = texts["CoreSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    require(after == before, "sharp conclusion")


def prepare():
    script = PREVIOUS / "spectrum.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed spectrum verifier")
    base = runpy.run_path(str(script))["prepare"]()
    extend = runpy.run_path(str(HERE.parent / "overlap_spinor_trace_recovery_20261230" / "spin.py"))["extend"]
    out = extend(base, HERE, "CoreEnd", "ConeEnd", "LocalCore", LIST, CLAIMS, RESULTS, (20, 40))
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
    print("PASS. Twenty-nine statement modules rebuilt apart. Conditional on the retained fields, norm totality and OneWard.")


if __name__ == "__main__":
    main()
