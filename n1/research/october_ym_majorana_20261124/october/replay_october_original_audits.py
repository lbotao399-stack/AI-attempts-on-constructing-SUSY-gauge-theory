"""Run the seven original October audit sources against a completed source build."""

import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


PROGRAMS = {
    "verification/CompactCheck": ("compact-check.log", ("COMPACT_ESTIMATE ",)),
    "YM": (None, ()),
    "verification/Inventory": ("build.log", ("DECLARATION_SCAN ", "INVENTORY_PASS")),
    "verification/Comparator": ("su2-check.log", ("YM.Examples.SU2.", "SU2_CHECK_PASS", "COMPARATOR_PASS")),
    "verification/Usage": ("usage.log", ("USAGE_PASS ",)),
    "Verify": ("kernel.log", ("ENDPOINT_AXIOMS ", "REPLAY_START ", "Entering kernel replay ", "REPLAY_PASS ")),
    "VerifyJoint": ("joint-check.log", ("TYPE_MATCH ", "ENDPOINT_AXIOMS ", "REPLAY_START ",
                                       "Entering kernel replay ", "REPLAY_PASS ")),
}
ROOT_LISTS = ("verification/headlines.txt", "verification/joint-headlines.txt")
PIN = json.loads(Path(__file__).with_name("october_original_source_audit_replay.json").read_text())


def digest(path):
    with path.open("rb") as source:
        value = sha256()
        for block in iter(lambda: source.read(1024 * 1024), b""):
            value.update(block)
        return value.hexdigest()


def check(condition, message):
    if not condition:
        raise ValueError(message)


def compare_tables(source, scratch):
    historical = source / "verification"
    generated = scratch / "verification"
    evidence = PIN["programs"]["verification/Usage"]["tables"]
    for key, filename in (("module_usage", "module-usage.tsv"), ("declaration_usage", "declaration-usage.tsv")):
        check(digest(historical / filename) == evidence[key]["release_sha256"], f"release hash: {filename}")
        check(digest(generated / filename) == evidence[key]["reproduced_sha256"], f"replay hash: {filename}")
    check(digest(generated / "module-usage.tsv") == digest(historical / "module-usage.tsv"), "module rows differ")

    fixes = {}
    for entry in evidence["source_line_discrepancies_checked_against_pinned_source"]:
        path = source / entry["source"]
        check(digest(path) == entry["pinned_source_sha256"], f"source hash: {path}")
        old = entry["release_tsv_line"]
        new = entry["reproduced_and_pinned_source_line"]
        name = entry["declaration"]
        decl = re.compile(r"^(?:private\s+)?lemma\s+" + re.escape(name.split(".")[-1]) + r"\b")
        hits = [i for i, line in enumerate(path.read_text().splitlines(), 1) if decl.match(line)]
        check(hits == [new], f"pinned source locator: {name}")
        fixes[entry["module"], name] = (str(old), str(new))
    filename = "declaration-usage.tsv"
    with (historical / filename).open(encoding="utf8", newline="") as before, \
         (generated / filename).open(encoding="utf8", newline="") as after:
        check(next(before) == next(after) == "module\tdeclaration\tstatus\theadline_witness\timmediate_user\tsource_line\n",
              "declaration header")
        seen = set()
        count = 0
        for count, row in enumerate(before, 1):
            fields = row.removesuffix("\n").split("\t")
            key = tuple(fields[:2])
            if key in fixes:
                old, new = fixes[key]
                check(key not in seen and fields[5] == old, f"release source locator: {key}")
                fields[5] = new
                seen.add(key)
            check(next(after, None) == "\t".join(fields) + "\n", f"declaration row {count}: {key}")
        check(after.readline() == "" and count == evidence["declaration_usage"]["rows_excluding_header"]
              and seen == set(fixes), "declaration row count or source locators")
    print(f"{count} declaration rows compared, {len(seen)} source line corrections", flush=True)


def check_log(module, source, output):
    reference_name, prefixes = PROGRAMS[module]
    actual = output.read_text()
    check(not re.search(r"(?:warning:|error:)", actual), f"diagnostic in {output}")
    if reference_name is None:
        check(not actual.strip(), f"unexpected output in {output}")
        return
    expected = (source / "verification" / reference_name).read_text()
    # The kernel writes its progress line to stderr and buffers its Lean log messages.
    def lines(text):
        return Counter(line for line in text.splitlines() if line.startswith(prefixes))
    def duplicate_types(text):
        return [re.sub(r"\s+", " ", block).strip()
                for block in re.findall(r"^DUPLICATE_THEOREM .*(?:\n[ \t].*)*", text, re.M)]
    check(lines(expected) and lines(actual) == lines(expected), f"Lean output differs in {output}")
    check(duplicate_types(actual) == duplicate_types(expected), f"duplicate theorem differs in {output}")


def run(source, scratch):
    for filename, expected in PIN["pinned_input_files_sha256"].items():
        check(digest(source / filename) == expected, f"pinned input hash: {filename}")
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=source, env=env, text=True).strip()
    binaries = Path(prefix) / "bin"
    version = subprocess.check_output([binaries / "lean", "--version"], text=True)
    check("4.32.0" in version and "8c9756b28d64dab099da31a4c09229a9e6a2ef35" in version,
          f"unexpected toolchain: {version}")
    env["PATH"] = str(binaries) + os.pathsep + env["PATH"]
    stock = subprocess.check_output([binaries / "lake", "env", "printenv", "LEAN_PATH"],
                                    cwd=source, env=env, text=True).strip().split(os.pathsep)
    search = [(source / path).resolve() for path in stock]
    objects = (source / ".lake/build/lib/lean").resolve()
    check(objects in search and (objects / "ConcreteSU2.olean").is_file() and
          (objects / "Challenge.olean").is_file(), "both completed source-build targets are required")
    scratch.mkdir()  # A fresh directory keeps released tables out of the output path.
    (scratch / "verification").mkdir()
    (scratch / "objects/verification").mkdir(parents=True)
    (scratch / "objects/YM").symlink_to(objects / "YM", target_is_directory=True)
    for path in [*(module + ".lean" for module in PROGRAMS), *ROOT_LISTS]:
        shutil.copyfile(source / path, scratch / path)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [scratch / "objects", *search]))
    env["LEAN_NUM_THREADS"] = "1"
    for module in PROGRAMS:
        output = scratch / (Path(module).name + ".log")
        with output.open("w") as log:
            subprocess.run([binaries / "lean", "-j1", "-M6144", "-DmaxHeartbeats=0", "-DmaxRecDepth=4096",
                            "--root=" + str(scratch), "-o", scratch / "objects" / (module + ".olean"),
                            module + ".lean"], cwd=scratch, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        check_log(module, source, output)
        print(f"{module} passed", flush=True)
        if module == "verification/Usage":
            compare_tables(source, scratch)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("run", "tables"))
    parser.add_argument("source_build", type=Path, help="pinned submission with both public targets built from source")
    parser.add_argument("scratch", type=Path, help="fresh directory for run, completed audit directory for tables")
    args = parser.parse_args()
    action = run if args.action == "run" else compare_tables
    action(args.source_build.resolve(), args.scratch.resolve())
