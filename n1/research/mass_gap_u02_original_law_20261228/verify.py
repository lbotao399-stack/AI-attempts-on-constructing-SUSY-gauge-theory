"""Replay the original U01 packet, its finite-law dependencies and the U02 proofs."""
import argparse
import hashlib
import json
import os
import re
import runpy
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent / "mass_gap_formal_20261227"
SPECTRAL = HERE.parent / "mass_gap_u01_admitted_spectral_20261228"
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
MODULE = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def run(*args, env=None):
    proc = subprocess.run(args, cwd=PROJECT, env=env, capture_output=True, text=True,
                          timeout=int(os.environ.get("LEAN_REPLAY_TIMEOUT", "1800")))
    if proc.returncode or proc.stderr.strip():
        raise RuntimeError(f"{args} exited {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout.strip()


def pinned(path, expected):
    data = path.read_bytes()
    blob = b"blob %d\0" % len(data) + data
    require(hashlib.sha1(blob).hexdigest() == expected, f"pin mismatch {path}")
    return data.decode("utf-8")


def check_report(stdout, name, expected):
    actual = set()
    for line in re.sub(r"\n[ \t]+", " ", stdout).splitlines():
        match = REPORT.fullmatch(line)
        require(match is not None, f"{name} unexpected diagnostic {line}")
        decl, axioms = match.groups()
        require(decl not in actual, f"repeated audit {decl}")
        require(set(axioms.split(", ") if axioms else []) <= ALLOWED, line)
        actual.add(decl)
    require(actual == expected, f"{name} audit mismatch {actual ^ expected}")


def sources():
    # Use the reviewed U01 roster even on shallow clones, checking both prior
    # source bytes and the final public bodies containing all helper reports.
    pinned(SPECTRAL / "verify.py", "0d62352b139d612aa9c416b7d33b423a04f3e778")
    original = runpy.run_path(str(SPECTRAL / "verify.py"))
    roster = json.loads(pinned(SPECTRAL / "PINNED_AUDIT.json",
                               "88d10d1bc6bdc067f392342ad207e12461c18f6d"))
    pinned(PROJECT / "lean-toolchain", "7aca1d8a939cc24c413eddd793671cdce7070b74")
    pinned(PROJECT / "lake-manifest.json", "992fa4b3e9e3b4ee008c8173c3991546f34f9683")
    pinned(PROJECT.parents[2] / "lean" / "verify_lean_suite.py",
           "b7572f046d82d54fdebc2580901057b8b4da2917")
    pinned(PROJECT / "verify.py", "c1c85da51091f4bafdac39df0f319f50a49fc8dc")
    formal = runpy.run_path(str(PROJECT / "verify.py"))
    result, audited = {}, set()

    def add(name, code, expected):
        require(MODULE.fullmatch(name) and name not in result, f"bad module {name}")
        require(expected and not expected & audited, f"{name} missing or repeated reports")
        imports = set(re.findall(r"^import XuGap\.(\w+)", code, flags=re.M))
        require(imports <= result.keys(), f"{name} missing imports {imports - result.keys()}")
        result[name] = (code, expected)
        audited.update(expected)

    for filename, (blob, count) in original["PRIOR"].items():
        code = pinned(HERE.parent / original["BASE"] / filename, blob)
        names = original["audit_names"](code)
        require(len(names) == count, filename)
        add(Path(filename).stem, code, names)
    for filename, record in roster.items():
        code = pinned(SPECTRAL / filename, record["public_blob"])
        names = original["audit_names"](code)
        require(names == set(record["declarations"]), filename)
        add(Path(filename).stem, code, names)
    require((len(result), len(audited)) == (19, 227), "U01 roster")

    pins = json.loads(pinned(HERE / "pins.json", "2efb97eb45bf779a9b00aa8ff6c088ccf6997fb2"),
                      object_pairs_hook=formal["unique_keys"])
    evidence = json.loads((PROJECT / "evidence.json").read_text(),
                          object_pairs_hook=formal["unique_keys"])["modules"]
    require(set(pins) == {"formal", "local"}, "pin sections")
    require({p.stem for p in HERE.glob("*.lean")} == set(pins["local"]), "local roster")
    for section, folder in (("formal", PROJECT / "XuGap"), ("local", HERE)):
        for name, blob in pins[section].items():
            require(MODULE.fullmatch(name), name)
            if section == "formal":
                require(evidence["XuGap." + name] == blob, f"{name} formal pin")
            else:
                require("XuGap." + name not in evidence, f"shadowed {name}")
            code = pinned(folder / (name + ".lean"), blob)
            clean = formal["CLEAN"](code)
            require(not formal["CORE"]["FORBIDDEN_TOKENS"].search(clean), name)
            require(not formal["EXTRA"].search(re.sub(r"#print\s+axioms", "", clean)), name)
            names = {"XuGap." + s for s in formal["DECL"].findall(clean)}
            reports = re.findall(r"(?m)^\s*#print axioms (\S+)\s*$", clean)
            require(set(reports) == names and len(reports) == len(names), f"{name} reports")
            add(name, code, names)
    require(len(result) == 169 and len(audited) == 1192, "full roster")
    require("XuGap.actualU1_original_finite_law" in result["OriginalAssembly"][1] and
            "XuGap.actualU1_every_finite_stage" in result["OriginalAssembly"][1],
            "terminal theorem missing")
    return result


def replay(code):
    require("version 4.19.0," in run("lean", "--version"), "Lean version")
    packages = json.loads((PROJECT / "lake-manifest.json").read_text())["packages"]
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [MATHLIB], "Mathlib")
    paths = []
    for pkg in packages:
        root = PROJECT / ".lake/packages" / pkg["name"]
        require(run("git", "-C", str(root), "rev-parse", "HEAD") == pkg["rev"], str(root))
        paths.append(str(root / ".lake/build/lib/lean"))
    with tempfile.TemporaryDirectory(prefix="original-law-") as td:
        folder = Path(td) / "XuGap"
        folder.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([td, *paths]), LEAN_NUM_THREADS="2")
        for name, (data, expected) in code.items():
            src = folder / (name + ".lean")
            src.write_text(data)
            stdout = run("lean", "-j2", "--trust=0", "-R", td, "-o", str(src.with_suffix(".olean")),
                         str(src), env=env)
            check_report(stdout, name, expected)
            print(f"{name} {len(expected)} checked", flush=True)
        umbrella = Path(td) / "All.lean"
        umbrella.write_text("".join(f"import XuGap.{m}\n" for m in code))
        require(not run("lean", "-j2", "--trust=0", "-R", td, str(umbrella), env=env),
                "combined imports")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    code = sources()
    total = sum(len(expected) for _, expected in code.values())
    print(f"PASS pins for {len(code)} modules with {total} reports.")
    if not args.sources_only:
        replay(code)
        print(f"PASS {total} trust-zero audits and combined imports.")


if __name__ == "__main__":
    main()
