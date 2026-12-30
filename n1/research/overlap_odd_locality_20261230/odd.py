"""Derive graded locality of odd fields for the original Schwartz tests."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_vacuum_recovery_20261230"
SCRIPT = "40119aab4df79eb7dcc6c6cf2ff3c25e72e5c7ba11753640f4d14936d7e95752"
PINS = "04e067db6703a51cd1c3312eb7810e554a0b2cca1343f780ea383cf34174eadb"
LIST = "30a5550025e975a02f30eefcc4784a77df532ba1c8791663f377c1d5a653741b"
CLAIMS = {
    "OddClaim": "814f11d26763d4902b72896cb18f70ae323270cd8c627e785d796eb4912ed7f3",
    "OddReduced": "7f6d4c808b23c3acba7d46044c74dccf6eb191e4634fafd43a1f228aedb9c444",
    "OddSharp": "a600a73c12fa32f2026adb5d28ca0c2381c01fd5a8ed5af9ccf3365e041cc542",
}
RESULTS = {
    "OddLocal.locality": "OddLocal.Claim",
    "OddLocal.restore": "OddLocal.Reduced",
    "OddLocal.gap": "OddLocal.Gap",
    "OddLocal.sharp": "OddLocal.ReducedSharp",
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
    core = fields("Core", "VacuumReduced", "structure Outer")
    outer = fields("Outer", "OddReduced", "def Reduced")
    removed = {"J_dim", "Θ_dim", "Θ_conserved", "stress_charge", "trace", "trace_mirror", "Θ_symm",
               "vacuum_lor", "charge_vacuum", "Fb_ne", "local_odd"}
    require((len(seed), len(core), len(outer)) == (15, 9, 24), "field counts")
    require(seed | core | outer == {k: v for k, v in original.items() if k not in removed},
            "the 48 retained fields")
    for name, key in (("Odd", "local_odd"), ("Cyclic", "cyclic")):
        body = texts["OddClaim"].decode().split(f"def {name} (T : Theory) : Prop :=")[1].split("\ndef ")[0]
        require(" ".join(body.split()) == original[key].split(" : ", 1)[1], key)
    before = texts["VacuumSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    after = texts["OddSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    require(after == before.replace("Core T", "VacuumBalance.Core T"), "sharp conclusion")


def prepare():
    script = PREVIOUS / "vacuum.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed vacuum verifier")
    base = runpy.run_path(str(script))["prepare"]()
    extend = runpy.run_path(str(HERE.parent / "overlap_spinor_trace_recovery_20261230" / "spin.py"))["extend"]
    out = extend(base, HERE, "OddEnd", "VacuumEnd", "OddLocal", LIST, CLAIMS, RESULTS, (43, 115))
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
    print("PASS. Twenty-one statement modules rebuilt apart. Conditional on the retained fields and OneWard.")


if __name__ == "__main__":
    main()
