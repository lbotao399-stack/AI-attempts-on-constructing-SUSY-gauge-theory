"""Replay the physical square, coefficient norm and phase at all ranks."""
import argparse
import hashlib
import json
import re
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "mass_gap_original_paired_occupation_20261228"
PROJECT = HERE.parent / "mass_gap_formal_20261227"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def pin(path, wanted):
    raw = path.read_bytes()
    require(hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest() == wanted, str(path))
    return raw.decode("utf-8")


pin(PRIOR / "verify.py", "457babe9301295fa322999cd7703233a3af1c412")
parent = runpy.run_path(str(PRIOR / "verify.py"))
replay = parent["replay"]


def sources():
    result = parent["sources"]()
    # The parent has verified the formal source scanner, toolchain
    # and library manifest pins. Reuse the same scanner and replayer.
    scanner = runpy.run_path(str(PROJECT / "verify.py"))
    names = set.union(*(rec[1] for rec in result.values()))
    ledger = json.loads((PROJECT / "evidence.json").read_text(),
                        object_pairs_hook=scanner["unique_keys"])["modules"]
    pins = json.loads(pin(HERE / "pins.json", "c57c12802cc8c493fcaa4618e9fe99afd42299d8"),
                      object_pairs_hook=scanner["unique_keys"])
    require({p.stem for p in HERE.glob("*.lean")} == set(pins), "local roster")
    count = 0
    for name, blob in pins.items():
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name), name)
        require(name not in result and "XuGap." + name not in ledger, f"shadowed {name}")
        src = pin(HERE / (name + ".lean"), blob)
        clean = scanner["CLEAN"](src)
        require(not scanner["CORE"]["FORBIDDEN_TOKENS"].search(clean), name)
        require(not scanner["EXTRA"].search(re.sub(r"#print\s+axioms", "", clean)), name)
        for line in re.findall(r"(?m)^import +(.+)$", clean):
            for dep in line.split():
                require(dep.startswith("Mathlib.") or
                        (dep.startswith("XuGap.") and dep[6:] in result), (name, dep))
        statements = {"XuGap." + t for t in scanner["DECL"].findall(clean)}
        prints = re.findall(r"(?m)^\s*#print axioms (\S+)\s*$", clean)
        require(statements and len(statements) == len(prints) and set(prints) == statements,
                f"reports {name}")
        require(not statements & names, f"reused report {name}")
        result[name] = src, statements
        names.update(statements)
        count += len(statements)
    require((len(pins), count) == (31, 119), "packet counts")
    require(set(["XuGap.actualU1_square_law","XuGap.actualU1_stage_square_law"]) <= names, "terminal theorem")
    return result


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
