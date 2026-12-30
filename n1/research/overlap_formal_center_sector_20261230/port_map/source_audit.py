"""Verify tree identities and dependency evidence. No donor text is persisted."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
MAIN = "2132234d97c878a75827fbc268fe8642d228f42d"
PORT = "f16318c1a7f9c442db24e901d70bd5e6a54a14a5"
DELTA = "8757e63716e14272c5301d99d98d2c37ea8e71e3"
DONOR = "986dd35e0c0c930b90b0cd5886fb066ff7126be0"
MATHLIB = "81a5d257c8e410db227a6665ed08f64fea08e997"
CORE = """Space/Index Lattice/Site CF/Cubes/Refine CF/Matter/Rep CF/Matter/Mass
CF/Matter/Pair CF/Prism/Gale CF/Oath/Eva CF/Sods/City CF/Sods/Knot CF/Kea/Mant
CF/Kea/Shift CF/Kea/Cool CF/Pic/Cash CF/Toron/Holonomy CF/Toron/Average
CF/Scree/Neutral CF/Lattice/Frame CF/Lattice/Overlap CF/Lattice/Anti CF/Lattice/Cliff
CF/Lattice/Reference CF/Lattice/Symbol"""
BPRESS = """Sheet SheetSum Tunnel SheetCost Neumann Tally SheetNet Template Slice Magnets Chord Count
Lute/Music Lute/Fifth Lute/Pebbles Lilac/Reveal Lilac/Rise Lilac/Leaf Lilac/Evil Lilac/Pommel
Hazel/Red Hazel/Rosetta Bias/Burn House/Labels House/Packet House/Shelves House/Gloves
Locale/Cubus Locale/Atlas Manna/Leaves Manna/Grains Manna/Oven Manna/Dish Calendar/First
Calendar/Escape Calendar/Magnate Huon/Picnic"""
BPROOF = """Centers Strip Cabinet/Slide Dream/Stage Dream/Gamma Dream/North Dream/Lotus Bias/Leather Bias/Chordal
Bias/Sloop Bias/Relate Bias/Shack Bias/Temple Tape/Vase Prime/Levy Prime/Flash Rise/Price
Start/Pay Start/Core Start/Camera Cabinet/Halo Cabinet/Revere Cabinet/Piece Pods/Cup
Pods/Camp Pods/Polar Pods/Arc Pods/Envelope Pods/Allowance Contour/Margin Contour/Tower"""
KEYS = ["YM/" + pre + p + ".lean" for pre, entries in
        [("", CORE), ("CF/BPress/", BPRESS), ("CF/BProof/", BPROOF)] for p in entries.split()]
MAIN_FILES = ["AGENTS.md","n1/AGENTS.md","NOVEMBER-CONSTRUCTION-PRIORITY.md","COORDINATION.md",
              "CONTRIBUTING.md", "n1/milestones/catalog.md","n1/milestones/ledger.json",
              "n1/milestones/obstructions.md","n1/research/INDEX.md","coordination/tasks.json",
              "n1/research/overlap_d11_nonexact_center_flux_20261226/Flux.lean"]
for folder, names in [
        ("overlap_adjoint_20261205", "measure_and_chiral gauge_weight overlap_spin_regulator_dec25 "
         "overlap_spin_limits_dec25 four_space_center_surfaces nonabelian_center_index spectral_mass"),
        ("overlap_d11_nonexact_center_flux_20261226", "README anchors pressure sources")]:
    MAIN_FILES.extend(f"n1/research/{folder}/{n}.md" for n in names.split())
PORT_FILES = ["formal/port.py", "formal/upstream.json", "formal/README.md", "paper/claims.json"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(root, *args):
    return subprocess.check_output(["git","--no-optional-locks","-C",root,*args])


def tree(root):
    """Hash path and file content. Like port.py ignore .git and .lake at all levels."""
    hashes = {}
    for base, dirs, files in os.walk(root):
        dirs[:] = [d for d in dirs if d not in (".git",".lake")]
        for name in files:
            f = Path(base) / name
            hashes[f.relative_to(root).as_posix()] = digest(f.read_bytes())
    raw = "".join(hashes[p]+"  "+p+"\n" for p in sorted(hashes)).encode()
    return hashes, {"count":len(hashes), "path_sha256": digest(raw)}


def imports(root, targets):
    # Lexical import closure only, not a declaration-use graph or a successful build.
    cache = {}
    def read(name):
        f = root / (name.replace(".","/") + ".lean")
        if not f.is_file():
            return None
        if name not in cache:
            src = re.sub(r"/-.*?-/", " ", f.read_text(), flags=re.S)
            cache[name] = re.findall(r"^\s*(?:public |meta )*import\s+(?:all )?([\w.]+)", src, re.M)
        return cache[name]
    counts = {}
    for t in targets:
        stack, seen, external = [t], set(), set()
        while stack:
            n = stack.pop()
            if n in seen:
                continue
            deps = read(n)
            if deps is None:
                external.add(n)
                continue
            seen.add(n)
            stack.extend(deps)
        counts[t] = {"local_including_self":len(seen), "direct_external_names":len(external),
                     "umbrella_mathlib":"Mathlib" in external, "external_non_mathlib":
                     sorted(n for n in external if not n.startswith("Mathlib"))}
        if t.endswith(".Lute.Music"):
            counts[t]["loads_pebbles"] = "YM.CF.BPress.Lute.Pebbles" in seen
            counts[t]["loads_fifth"] = "YM.CF.BPress.Lute.Fifth" in seen
            counts[t]["tile_namespace_candidates"] = [n for n in sorted(seen)
                    if re.search(r"^namespace (?:[\w.]+\.)?Tile\s*$",
                                 (root / (n.replace(".", "/") + ".lean")).read_text(), re.M)]
    return counts


def show(root, rev, file):
    return git(root, "show", f"{rev}:{file}")


def collect(args):
    repo,donor,frozen,later = args.repo,args.donor,args.frozen,args.delta
    if git(donor,"rev-parse","HEAD").decode().strip() != DONOR or git(donor,"status","--porcelain"):
        raise ValueError("expected clean exact donor")
    data = {"commits":{}, "inputs":{}, "trees":{}, "files":{}}
    for rev,root,files in [(MAIN,repo,MAIN_FILES), (PORT,repo,PORT_FILES),
                           (DELTA,repo,PORT_FILES+["AGENTS.md","docs/maintenance/classify_research.py"]),
                           (DONOR,donor,[])]:
        data["commits"][rev] = git(root,"rev-parse",rev+"^{tree}").decode().strip()
        data["inputs"][rev] = {f:digest(show(root,rev,f)) for f in files}
    for key,root in [("donor",donor),("frozen",frozen),("delta",later)]:
        hashes, manifest = tree(root)
        data["trees"][key] = manifest
        for f in KEYS:
            data["files"].setdefault(f,{})[key] = hashes.get(f)
            if key == "frozen" and f not in hashes and not f.endswith("/Scree/Neutral.lean"):
                raise FileNotFoundError(f)
        pkg = json.loads((root/"lake-manifest.json").read_text())["packages"]
        pins = {p["name"]:p["rev"] for p in pkg}
        if pins["mathlib"] != MATHLIB or (root/"lean-toolchain").read_text().strip() != "leanprover/lean4:v4.32.0":
            raise ValueError("toolchain or dependency drift")
        if "packages" in data and pins != data["packages"]:
            raise ValueError("manifest versions differ")
        data["packages"] = pins
    if args.packages:
        for k,rev in data["packages"].items():
            p = frozen/".lake"/"packages"/k
            if git(p,"rev-parse","HEAD").decode().strip() != rev or git(p,"status","--porcelain","-uno"):
                raise ValueError("package drift "+k)
    targets = ["YM.CF."+s for s in ["Matter.Mass","Sods.Knot","Prism.Gale","BProof.Bias.Leather",
               "BPress.SheetSum","BPress.Lute.Music","BPress.Lilac.Reveal","BPress.Manna.Leaves"]]
    data["lexical_imports"] = imports(frozen,targets)
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("repo","donor","frozen","delta"):
        p.add_argument(k,type=Path)
    p.add_argument("--packages",action="store_true")
    p.add_argument("--record",action="store_true",help="initial author run only")
    args = p.parse_args()
    data = collect(args)
    target = HERE/"source.json"
    if args.record:
        with target.open("x") as fd:
            json.dump(data,fd,sort_keys=True,indent=2)
            fd.write("\n")
    if data != json.loads(target.read_text()):
        raise ValueError("pinned record mismatch")
    print("PASS source pin checks",len(data["files"]),"selected donor/port paths")
    print("package check", "manifest and local checkouts" if args.packages else "manifest")
    print(json.dumps(data["trees"],sort_keys=True))
    print("lexical import closure",json.dumps(data["lexical_imports"],sort_keys=True))
    print("delta in selected paths", [k for k,v in data["files"].items() if v["frozen"] != v["delta"]])


if __name__ == "__main__":
    main()
