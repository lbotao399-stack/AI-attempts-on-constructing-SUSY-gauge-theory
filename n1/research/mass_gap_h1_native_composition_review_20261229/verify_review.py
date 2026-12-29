"""Replay and inspect the original XuGap native composition at a fixed commit.

The dependency walk is over Lean declaration values. An edge is not a
grade, a normalization comparison, or a proof of physical existence.
"""
import argparse
from collections import deque
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


BASE = "a994999b3920537b5002fc89e3e3beb09e5826ae"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
POINT = Path("n1/research/mass_gap_h1_native_point_transfer_20261228")
FORMAL = Path("n1/research/mass_gap_formal_20261227")
CARDS = Path("n1/research/mass_gap_h1_u1_progress_20261228")
SHA256 = {
    POINT / "verify.py": "b1b98a763d7bfb325df5776e59160f8c54a271eb799f34f628cd26524caae70e",
    POINT / "sources.json": "a225276ee9c47b584468b03dc1ed49988808c0d4e46152dd4cae9e7bf8ea4162",
    FORMAL / "lake-manifest.json": "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936",
    FORMAL / "lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    CARDS / "rubric.json": "4ade813c71741b1b9da75b9c604c35dec9b488deb26eb3f3d2acde5b0d832c8e",
    CARDS / "initial.json": "44483a24f8508f3a12438f7ca5a9230ba1a1dc5fdb754528a849afd03504bd0c",
}
PUBLIC = "6a19c9b182a2702911f08530667598e7ce16c4fb9fe36055ac9ffcbab03fa08a"
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(test, msg):
    if not test:
        raise ValueError(msg)


def call(where, *cmd, env=None):
    p = subprocess.run(cmd, cwd=where, env=env, capture_output=True, timeout=5400)
    if p.returncode or p.stderr.strip():
        raise RuntimeError(f"{cmd} failed\n{p.stdout[:5000].decode(errors='replace')}\n"
                           f"{p.stderr[:3000].decode(errors='replace')}")
    return p.stdout


def extract(dest):
    """Use the exact Git blobs, including the original verifier, on later main."""
    lock = POINT / "sources.json"
    raw = call(ROOT, "git", "show", f"{BASE}:{lock}")
    check(sha256(raw).hexdigest() == SHA256[lock], "wrong source manifest")
    spec = json.loads(raw)
    pins = dict(SHA256)
    for name, row in spec.items():
        path = Path(row["path"])
        check(not path.is_absolute() and ".." not in path.parts, name)
        check(path not in pins, f"duplicate file {name}")
        pins[path] = row["sha256"]
    check(len(spec) == 2047 and sum(row["prints"] for row in spec.values()) == 7403,
          "unexpected closure")
    batch = "".join(f"{BASE}:{p.as_posix()}\n" for p in pins).encode()
    proc = subprocess.run(["git", "cat-file", "--batch"], cwd=ROOT, input=batch,
                          capture_output=True, check=True)
    pos = 0
    for path, digest in pins.items():
        end = proc.stdout.index(b"\n", pos)
        _, kind, length = proc.stdout[pos:end].split()
        begin = end + 1
        pos = begin + int(length) + 1
        data = proc.stdout[begin:pos-1]
        check(kind == b"blob" and sha256(data).hexdigest() == digest, path)
        dst = dest / path
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_bytes(data)
    check(pos == len(proc.stdout) and not proc.stderr, "unexpected Git response")
    return spec


def environment(src):
    project = ROOT / FORMAL
    version = call(project, "lean", "--version").decode()
    check("4.19.0," in version and "6caaee842e94" in version, version)
    lean = Path(call(project, "lean", "--print-prefix").decode().strip()) / "bin/lean"
    roots = []
    for item in json.loads((src / FORMAL / "lake-manifest.json").read_text())["packages"]:
        pkg = project / ".lake/packages" / item["name"]
        check(call(pkg, "git", "rev-parse", "HEAD").decode().strip() == item["rev"], pkg)
        lib = pkg / ".lake/build/lib/lean"
        if lib.is_dir():
            for root in ("XuGap", "LocalBounds", "D4Bridge", "MassGapBootstrap", "ChiralRootDescent"):
                check(not (lib / root).exists() and not (lib / (root+".olean")).exists(), lib)
            roots.append(str(lib.resolve()))
    check(roots, "missing matching Mathlib dependencies")
    return lean, roots


def reports(path, expected):
    seen = set()
    for line in re.sub(r"\n[ \t]+", " ", path.read_text().strip()).splitlines():
        match = REPORT.fullmatch(line)
        check(match, f"{path}: {line}")
        name, deps = match.groups()
        check(name not in seen and (not deps or set(deps.split(", ")) <= ALLOWED), line)
        seen.add(name)
    check(seen == expected, f"{path}: mismatched names {seen ^ expected}")


def choose_driver(src, timeout):
    """Keep the original on disk. Only the trial copy gets the time allowance."""
    original = src / POINT / "verify.py"
    if timeout == 5400:
        return original
    check(isinstance(timeout, int) and timeout > 0, "invalid Lean timeout")
    data = original.read_bytes()
    anchor = b"capture_output=True, timeout=5400)"
    check(data.count(anchor) == 1, "unknown process wrapper")
    driver = original.with_name("review_driver.py")
    driver.write_bytes(data.replace(anchor, b"capture_output=True, timeout=%d)" % timeout))
    return driver


def inspect_build(stage, spec):
    public = set()
    found = set()
    for name, row in spec.items():
        path = stage.joinpath(*name.split(".")).with_suffix(".lean")
        check(sha256(path.read_bytes()).hexdigest() == row["sha256"], path)
        check(path.with_suffix(".olean").is_file(), name)
        names = re.findall(r"(?m)^#print axioms\s+([\w.']+)\s*$", path.read_text())
        expected = {k if "." in k else name + "." + k for k in names}
        check(len(expected) == len(names) == row["prints"] and not expected & found, name)
        found.update(expected)
        reports(stage / "reports" / (name + ".log"), expected)
        if name.startswith("D4Bridge."):
            public.update(expected)
    program = "import D4Bridge.PartnerGap\n" + "".join(
        f"#print axioms {n}\n" for n in sorted(public))
    check((stage / "PublicCheck.lean").read_bytes() == program.encode(), "public input")
    check((stage / "PublicCheck.olean").is_file(), "incomplete public replay")
    single = stage / "reports/PublicCheck.log"
    reports(single, public)
    check(len(public) == 1171 and sha256(single.read_bytes()).hexdigest() == PUBLIC,
          "single-import replay differs from the published report")
    print(f"Verified {len(spec)} source objects and {len(found)} declaration reports, "
          f"including {len(public)} repeated from one import")

# Each list is an ordered path of references. Consecutive checkpoints
# can be separated by other declarations (including auxiliary theorems).
PREFIX = "XuGap.NativeSchwartz."
CURRENTS = "gap_from_continuum_currents"
CIRCLES = "gap_of_current_circles"
CHECKED = PREFIX + "CompositionReview.without_net"
COMPONENT = PREFIX + "CompositionReview.component_check"
PATHS = {
    "compatible stress": [CHECKED, "XuGap.StressNormalization.realize"],
    "compatible charge": [CHECKED, "XuGap.MultipletChart.exhausts.ward"],
    "compatible names": [CHECKED, "XuGap.MultipletChart.names_hook"],
    "compatible circles": [CHECKED, "circles_from_continuum"],
    "compatible native limit": [CHECKED, "gap_of_measured_circles", "gradient_small_tensor",
                                "core_curl_criterion", "original_decay"],
    "strict component": [COMPONENT, "component_of_pair", "root_of_pair",
                         "XuGap.StressPair.detects"],
    "component tail": [COMPONENT, "component_of_pair", "XuGap.OuterBands.tail"],
    "original tensor lines": ["physical_of_tensors", "XuGap.CommonCollision.laboratory"],
    "angular construction": [CURRENTS, "circles_from_continuum", "XuGap.WilsonIdentity.circles"],
    "two orientations": [CURRENTS, CIRCLES, "XuGap.PhysicalCircles.both",
                         "XuGap.PhysicalCircle.reflected"],
    "circle elimination": [CURRENTS, CIRCLES, "small_of_pair", "core_curl_criterion",
                           "curl_criterion", "XuGap.ShellTranslations.curl_estimate",
                           "XuGap.ShellTranslations.circle"],
    "two physical curls": [CURRENTS, CIRCLES, "small_of_pair", "fixed_chiral"],
    "actual point limit": [CURRENTS, CIRCLES, "small_of_pair", "core_curl_criterion",
                           "curl_criterion", "odd_criterion", "forward_profile_iff",
                           "profile_iff", "rate_limit", "rate_dyadic", "rate_decay",
                           "raw_decay", "original_decay", "low_zero"],
    "point obstruction": ["original_decay", "XuGap.ActualUltraPreHilbert.actualNativeWitness_of_normLower"],
    "charge application": [CURRENTS, CIRCLES, "small_of_pair", "fifth_of_pair", "fifth_action"],
    "stress trace": [CURRENTS, "physicalStress", "measured_identity"],
    "translated commutator": [CURRENTS, "weak_ordinary", "ordinary_profiles"],
    "physical calibration": ["current_limit_iff", "translation_of_words", "weak_ordinary"],
    "quadratic split": [CURRENTS, CIRCLES, "gap_of_measured_split",
                        "XuGap.ContinuumSector.gap_of_split", "XuGap.ContinuumSector.estimates_of_split",
                        "XuGap.ContinuumSector.physical_quadratic"],
    "whole sector": [CURRENTS, CIRCLES, "gap_of_measured_split",
                     "XuGap.ContinuumSector.gap_of_split", "XuGap.ContinuumSector.gap_of_bands",
                     "XuGap.ContinuumSector.energy_vanish"],
    "invariant mass": [CURRENTS, "XuGap.ContinuumSector.gap_of_bands",
                       "XuGap.ContinuumSector.vacuum_range_mass"],
    "vacuum": [CURRENTS, "XuGap.JointSpectrum.vacuum_projection"],
    "original current labels": ["gap_of_weak_chart", "weak_ordinary"],
    "official spectral cut": ["XuGap.MultipletChart.gap_from_continuum",
                             "XuGap.JointSpectrum.cut_kernel"],
}


def shortest(edges, a, b):
    queue = deque([[a]])
    used = {a}
    while queue:
        path = queue.popleft()
        for item in sorted(edges[path[-1]]):
            if item == b:
                return path + [item]
            if item not in used:
                used.add(item)
                queue.append(path + [item])
    raise ValueError(f"no value-level dependency path from {a} to {b}")


def trace(stage, spec, lean, libs):
    # Keep all review objects separate from the donor directory.
    with tempfile.TemporaryDirectory() as review_dir:
        root = Path(review_dir)
        for name in ("Compatibility.lean", "ProofReferences.lean"):
            (root / name).write_bytes((HERE / name).read_bytes())
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(root), str(stage), *libs]),
                   LEAN_NUM_THREADS="1")
        raw = call(root, lean, "-j1", "--trust=0", "-o", "Compatibility.olean",
                   "Compatibility.lean", env=env)
        log = root / "compatibility.log"
        log.write_bytes(raw)
        reports(log, {PREFIX + "CompositionReview." + n for n in
                      ("component_check", "without_net", "official_signature")} |
                     {"XuGap.StressNormalization.realize"})
        output = call(root, lean, "-j1", "--trust=0", "ProofReferences.lean", env=env)
        print("Three review applications and original stress definition checked, official signature alpha-equivalent")
    edges = {}
    for line in output.decode().splitlines():
        mod, name, *deps = line.split("\t")
        check((mod in spec or mod == "Compatibility") and name not in edges, line)
        edges[name] = set(deps) - {""}
    check(all(ds <= edges.keys() for ds in edges.values()), "incomplete graph")
    avoid = {"XuGap.MultipletChart.gap_from_continuum", PREFIX + CURRENTS}
    reached, stack = set(), [PREFIX + "CompositionReview.official_signature"]
    while stack:
        name = stack.pop()
        if name not in reached:
            reached.add(name)
            stack.extend(edges[name])
    check(not reached & avoid, "test used an excluded full gap theorem")
    canonical = json.dumps({n: sorted(deps) for n, deps in edges.items()}, sort_keys=True,
                           separators=(",", ":")).encode()
    print(f"Read {len(edges)} reachable project declarations, {len(reached)} on the new route")
    print("Internal value references SHA-256", sha256(canonical).hexdigest())
    for label, steps in PATHS.items():
        names = [n if "." in n else PREFIX + n for n in steps]
        seq = [names[0]]
        for a, b in zip(names, names[1:]):
            seq += shortest(edges, a, b)[1:]
        print(label, " -> ".join(n.removeprefix(PREFIX) for n in seq))
    print(f"PASS {len(PATHS)} paths. This checks named connections, not their mathematical scope.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--lean-timeout", type=int, default=21600,
                        help="seconds per Lean process in a fresh build (5400 for original driver)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true")
    mode.add_argument("--audit", type=Path, help="inspect a trusted local replay without rebuilding")
    mode.add_argument("--out", type=Path, help="build into a new directory and keep the results")
    a = parser.parse_args()
    check(a.jobs >= 1, "positive job count required")
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "source"
        spec = extract(src)
        cmd = [sys.executable, "-I", "-B", "-W", "error", str(src / POINT / "verify.py")]
        if a.sources_only:
            subprocess.run([*cmd, "--sources-only"], check=True)
            return
        lean, libs = environment(src)
        stage = (a.audit or a.out or Path(tmp) / "replay").resolve()
        if a.audit is None:
            cmd[-1] = str(choose_driver(src, a.lean_timeout))
            cmd += ["--lean", str(lean), "--jobs", str(a.jobs), "--out", str(stage)]
            for lib in libs:
                cmd += ["--library", lib]
            subprocess.run(cmd, check=True)
        inspect_build(stage, spec)
        trace(stage, spec, lean, libs)


if __name__ == "__main__":
    main()
