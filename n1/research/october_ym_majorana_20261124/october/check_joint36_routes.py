"""Check the public compiled proof routes to October's compact gauge supplier."""
import argparse
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


RAIN = "YM.PhysicalNext.Repeat.Rain."
ORIGINAL = RAIN + "glazing"
INTERVAL = RAIN + "OctoberRecovery.interval_offering"
COMPACT = RAIN + "OctoberRecovery.compact_offering"


def load(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("packet", "submission", "review", "objects", "reader", "output"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--driver-sources", type=Path)
    args = parser.parse_args()
    packet = args.packet
    source = args.driver_sources or packet
    prior = load(packet / "check_joint35_routes.py")
    geo = load(packet / "absolute_integral_ancestry/audit.py")
    sha = prior.sha
    receipt35 = json.loads((packet / "joint35_dependency_routes.json").read_text())
    input32 = packet / "joint32_dependency_routes.json"
    if sha(input32) != receipt35["joint32_routes_sha256"]:
        raise ValueError("Changed joint32 receipt")
    pairs32 = json.loads(input32.read_text())["replacement_pairs"]
    pairs35 = pairs32 | receipt35["extra_replacements"]
    pairs36 = pairs35 | {ORIGINAL: INTERVAL}
    graph_fold = (packet / "OctoberProofGraph.lean").read_text()
    fold = graph_fold[graph_fold.index("private partial def projectionOwners"):graph_fold.index("structure Reverse")].strip()
    reader_source = packet / "absolute_integral_ancestry/ReadGeode.lean"
    if fold not in reader_source.read_text():
        raise ValueError("Native dependency fold differs from the kernel replay fold")
    logs = {str(count): prior.kernel_log(args.objects / f"OctoberJoint{count}Replay.log", pairs)
            for count, pairs in ((35, pairs35), (36, pairs36))}
    if logs["35"] != receipt35["kernel_logs"]["replaced35"] or len(pairs36) != 36:
        raise ValueError("Previous 35-body list or transcript differs")
    records = json.loads((args.objects / "result.json").read_text())
    if records["status"] != "passed" or records["suite"] != "joint-36":
        raise ValueError("Missing successful joint-36 replay")
    hashes = {}
    for module in ("OctoberCompactOffering", "OctoberJoint36Replay"):
        row = records["exercises"][module]
        hashes[module] = {"source_sha256": sha(source / (module + ".lean")),
                          "object_sha256": sha(args.objects / (module + ".olean")),
                          "log_sha256": sha(args.objects / (module + ".log"))}
        if row["exit"] != 0 or any(row[key] != value for key, value in hashes[module].items()):
            raise ValueError(("Driver input differs from the replay", module))
    driver = (source / "OctoberJoint36Replay.lean").read_text()
    explicit = re.findall(r"\(\x60\x60([\w.]+),\s*\x60\x60([\w.]+)\)", driver)
    expected = [("YM.Holder.finite_lip", "Chronological.finite_lip"), *list(pairs36.items())[-4:]]
    if [(original, alternate) for alternate, original in explicit] != expected:
        raise ValueError("Driver differs from the ordered kernel substitutions")
    dirs = [args.objects, args.review, args.submission / ".lake/build/lib/lean"]
    seeds = re.findall(r"^import (\w+)$", driver, re.M)
    files, ids, owners, offsets, duplicates = prior.inventory(geo, dirs, seeds)
    print(f"Read {len(files)} project objects, {len(ids)} declaration names", flush=True)
    queries = [(ORIGINAL, []), (INTERVAL, []), (COMPACT, []),
               (INTERVAL, [ORIGINAL]), (COMPACT, [INTERVAL]), (COMPACT, [ORIGINAL])]
    result, witnesses = {}, {}
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp)
        selector = scratch / "hashes.txt"
        selector.write_text("".join(f"{key}\n" for key in ids))

        def rows(_lean, mode, selected, objects, scratch):
            listing = scratch / "objects.txt"
            for group in geo.batches(objects):
                listing.write_text("".join(f"{p.resolve()}\n" for p in group))
                worker = subprocess.run([args.reader, mode, selected, listing], text=True,
                                        capture_output=True, check=True, timeout=90)
                yield from (json.loads(line) for line in worker.stdout.splitlines())

        geo.lean_rows = rows
        project = geo.Project(ids, rows(None, "edges", selector, files, scratch), set(pairs36))
        print(f"Read {len(project.entries)} first-record references", flush=True)
        for mode, pairs in (("submitted", {}), ("replaced35", pairs35), ("replaced36", pairs36)):
            def survey(upper):
                reverse = project.reverse(pairs, upper)
                answers = {r: [] for r in prior.ROOTS}
                for target, excluded in queries:
                    trail = geo.readers(reverse, project.ids[target], {project.ids[n] for n in excluded})
                    for root in prior.ROOTS:
                        answers[root].append(geo.route(project, trail, project.ids[root]))
                return answers

            lower, upper = survey(False), survey(True)
            for root in prior.ROOTS:
                lengths = lambda row: [len(p) - 1 if p else None for p in row]
                if lengths(lower[root]) != lengths(upper[root]):
                    raise ValueError(("Ambiguous duplicate declaration", mode, root))
                if not lower[root][0]:
                    raise ValueError(("Original supplier unreachable", mode, root))
                if mode == "replaced36":
                    if lower[root][2][-3:] != [ORIGINAL, INTERVAL, COMPACT] or any(lower[root][3:]):
                        raise ValueError(("Compact reset route changed", root))
                elif any(lower[root][1:]):
                    raise ValueError(("New reset already reachable", mode, root))
                print(mode, root, lengths(lower[root]), flush=True)
            result[mode] = lower
            witnesses[mode] = geo.confirm(None, scratch, project, [p for r in lower.values() for p in r],
                                          pairs, files, owners, offsets, duplicates)
    receipt = {"status": "passed", "submission_commit": receipt35["submission_commit"],
               "project_objects": len(files), "project_declarations": len(ids),
               "first_record_references": len(project.entries), "duplicate_names": len(duplicates),
               "different_duplicate_references": len(project.variants), "ordered_kernel_logs": logs,
               "queries_target_and_exclusions": queries, "routes": result, "exact_name_witnesses": witnesses,
               "bound_driver_inputs": hashes, "portable_replay_sha256": sha(args.objects / "result.json"),
               "prior_receipt_sha256": sha(packet / "joint35_dependency_routes.json"),
               "reader_source_sha256": sha(reader_source), "graph_reader_sha256": sha(Path(geo.__file__)),
               "prior_checker_sha256": sha(Path(prior.__file__)), "checker_sha256": sha(Path(__file__))}
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    main()
