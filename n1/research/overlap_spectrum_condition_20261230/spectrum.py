"""Derive the translation spectrum condition from the supercharge Gram identity."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "overlap_odd_locality_20261230"
SCRIPT = "5855a2e92ad9593d8b4a159d5dad42f262c73e9776dce766aa24eb3861b2229b"
PINS = "0b39819d2692d57daff776ee8b71653a68c7bee109ae3012081af2b8fce4fc63"
LIST = "3b253f0e164a88caf8dd3cbe71a8c73e7732e2cd0adbe3b1957622fd60b07805"
CLAIMS = {
    "ConeClaim": "5348e85875cfea5b832b0f8d7d5fa2b748f2a813e1f05756294f15e06bd18e20",
    "ConeTarget": "6c71f53c192532064c005196204fa5057649cf5e6aaf949cb09cfb32d5d45ff6",
    "ConeReduced": "7a9ee2b03c04e34123d495e7ad80a4292545c2dbd5aae051c40747b086f085fe",
    "ConeSharp": "83f9d3087b9c069d4bda9e968189b9c83c3f2bd32b414cdea6f8fbbd829a9256",
}
RESULTS = {
    "SUSYCone.spectrum": "SUSYCone.Claim",
    "SUSYCone.support": "SUSYCone.Support",
    "SUSYCone.restore": "SUSYCone.Reduced",
    "SUSYCone.gap": "SUSYCone.Gap",
    "SUSYCone.sharp": "SUSYCone.ReducedSharp",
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
    outer = fields("Outer", "ConeReduced", "def Reduced")
    removed = {"J_dim", "Θ_dim", "Θ_conserved", "stress_charge", "trace", "trace_mirror", "Θ_symm",
               "vacuum_lor", "charge_vacuum", "Fb_ne", "local_odd", "spectrum"}
    require((len(seed), len(core), len(outer)) == (15, 9, 23), "field counts")
    require(seed | core | outer == {k: v for k, v in original.items() if k not in removed},
            "the 47 retained fields")
    charges = fields("Charges", "ConeClaim", "def Claim")
    require(charges == {k: original[k] for k in ("a_pos", "charge_star", "charge_mixed")},
            "supercharge hypotheses")
    before = texts["OddSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    after = texts["ConeSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    require(after == before, "sharp conclusion")


def prepare():
    script = PREVIOUS / "odd.py"
    if sha256(script.read_bytes()).hexdigest() != SCRIPT or \
            sha256((PREVIOUS / "SHA256SUMS").read_bytes()).hexdigest() != PINS:
        raise ValueError("changed odd locality verifier")
    base = runpy.run_path(str(script))["prepare"]()
    extend = runpy.run_path(str(HERE.parent / "overlap_spinor_trace_recovery_20261230" / "spin.py"))["extend"]
    out = extend(base, HERE, "ConeEnd", "OddEnd", "SUSYCone", LIST, CLAIMS, RESULTS, (20, 41))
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
    print("PASS. Twenty-five statement modules rebuilt apart. Conditional on the retained fields and OneWard.")


if __name__ == "__main__":
    main()
