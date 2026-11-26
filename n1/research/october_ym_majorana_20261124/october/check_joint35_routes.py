"""Compare direct compiled proof routes into the three inverse-shooting replacements."""
import argparse
from array import array
from collections import defaultdict
import hashlib
import importlib.util
import json
import mmap
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile


ROOTS = ("YangMills.jointExistence", "YMReview.Acceptance.combined_acceptance", "YMReview.OPE.constructed")
CONTEST = "YM.PhysicalNext.Repeat.Muse.Contest."
RALLY = "YM.FullVolume.Amp.Rally."
NEW_MODULES = ("OctoberInverseTrialDistance", "OctoberInverseTrialUniqueness", "OctoberRallyPicard")


def sha(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def inventory(geo, directories, seeds):
    paths, ids, owners, offsets, duplicates = [], {}, array("I"), array("I"), defaultdict(list)
    todo, seen = list(seeds), set()
    while todo:
        module = todo.pop()
        if module in seen or module.split(".", 1)[0] in geo.LIBRARIES:
            continue
        seen.add(module)
        suffix = Path(*module.split(".")).with_suffix(".olean")
        found = [directory / suffix for directory in directories if (directory / suffix).is_file()]
        if len(found) != 1:
            raise ValueError(("Missing or ambiguous object", module, found))
        path = found[0]
        number = len(paths)
        paths.append(path)
        with path.open("rb") as handle, mmap.mmap(handle.fileno(), 0, access=mmap.ACCESS_READ) as data:
            todo.extend(sorted(geo.compiled_imports(data)))
            base = geo.word(data, 80)
            header = geo.word(data, 88) - base
            names = geo.word(data, header + 16) - base
            count = geo.word(data, names + 8)
            if count != geo.word(data, names + 16):
                raise ValueError(("Invalid declaration header", path))
            for i in range(count):
                offset = geo.word(data, names + 24 + 8 * i) - base
                if struct.unpack_from("<iHBB", data, offset) not in {(0, 32, 2, 1), (0, 32, 2, 2)}:
                    raise ValueError(("Unsupported Lean name", path, offset))
                key = geo.word(data, offset + 24)
                if key in ids:
                    duplicates[ids[key]].append((number, offset))
                else:
                    ids[key] = len(ids)
                    owners.append(number)
                    offsets.append(offset)
    return paths, ids, owners, offsets, duplicates


def kernel_log(path, pairs):
    lines = path.read_text().splitlines()
    verdicts = [line for line in lines if line.startswith("KERNEL_REPLACEMENTS_")]
    count = len(pairs)
    if len(verdicts) != 1 or not re.fullmatch(
        rf"KERNEL_REPLACEMENTS_PASS declarations=[1-9][0-9]* external=[1-9][0-9]* replaced={count} aliases=0",
        verdicts[0],
    ):
        raise ValueError(("Expected positive kernel result", path))
    if [line for line in lines if line.startswith("KERNEL_REPLACED ")] != [
        f"KERNEL_REPLACED {original} BY {alternate}" for original, alternate in pairs.items()
    ]:
        raise ValueError(("Kernel replacement list differs from source", path))
    return {"verdict": verdicts[0], "sha256": sha(path)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("packet", "submission", "committee", "source35", "reader", "output"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--driver-sources", type=Path)
    parser.add_argument("--source22", type=Path, help="Separate source-built 22-body prefix if used")
    parser.add_argument("--source25", type=Path, help="Separate source-built 25-body prefix if used")
    args = parser.parse_args()
    sources = args.driver_sources or args.packet
    audit = args.packet / "absolute_integral_ancestry/audit.py"
    spec = importlib.util.spec_from_file_location("absolute_graph", audit)
    geo = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(geo)
    fold = (args.packet / "OctoberProofGraph.lean").read_text()
    reader_source = args.packet / "absolute_integral_ancestry/ReadGeode.lean"
    if fold[fold.index("private partial def projectionOwners"):fold.index("structure Reverse")].strip() not in reader_source.read_text():
        raise ValueError("Reader dependency fold differs from the replay driver")
    prior = args.packet / "joint32_dependency_routes.json"
    prior_receipt = json.loads(prior.read_text())
    pairs32 = prior_receipt["replacement_pairs"]
    log32 = kernel_log(args.source35 / "OctoberJoint32Replay.log", pairs32)
    if log32["sha256"] != prior_receipt["joint_kernel_log_sha256"] or len(pairs32) != 32:
        raise ValueError("Prior receipt does not bind this 32-body run")
    driver = sources / "OctoberJoint35Replay.lean"
    source = driver.read_text()
    found = re.findall(r"\(\x60\x60([\w.]+),\s*\x60\x60([\w.]+)\)", source)
    if found[:1] != [("Chronological.finite_lip", "YM.Holder.finite_lip")]:
        raise ValueError("Changed inherited joint-32 pair")
    targets = {original: alternate for alternate, original in found[1:]}
    expected = {
        prefix + leaf: prefix + "OctoberInverse." + leaf
        for prefix, leaf in ((CONTEST, "track"), (CONTEST, "one"), (RALLY, "payable"))
    }
    if list(targets.items()) != list(expected.items()) or set(targets).intersection(pairs32):
        raise ValueError("Inverse-shooting replacement source map changed")
    pairs35 = pairs32 | targets
    log35 = kernel_log(args.source35 / "OctoberJoint35Replay.log", pairs35)
    # A consumer can access track_sharp via the recovered one body even when it bypasses track.
    queries = []
    for original, alternate in targets.items():
        queries += [(original, []), (alternate, []), (alternate, [original])]
    queries += [
        (CONTEST + "OctoberInverse.track_sharp", [CONTEST + "track", targets[CONTEST + "track"]]),
        (CONTEST + "OctoberInverse.transported_residual", []),
        (RALLY + "OctoberInverse.errors", []),
        (RALLY + "OctoberInverse.picard", []),
    ]
    seeds = re.findall(r"^import (\w+)$", source, re.M)
    if seeds != ["OctoberJoint32Replay", "OctoberInverseTrialUniqueness", "OctoberRallyPicard"]:
        raise ValueError("Joint driver imports changed")
    directories = list(dict.fromkeys(path.resolve() for path in (
        args.source35, args.source25, args.source22, args.committee, args.submission / ".lake/build/lib/lean"
    ) if path is not None))
    files, ids, owners, offsets, duplicates = inventory(geo, directories, seeds)
    print(f"Read import closure of {len(files)} objects, {len(ids)} distinct names", flush=True)
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp)
        selector = scratch / "hashes.txt"
        selector.write_text("".join(f"{key}\n" for key in ids))

        def native_rows(_lean, mode, selected, objects, scratch):
            listing = scratch / "objects.txt"
            for group in geo.batches(objects):
                listing.write_text("".join(f"{path.resolve()}\n" for path in group))
                output = subprocess.run([args.reader, mode, selected, listing], check=True, text=True, capture_output=True)
                for line in output.stdout.splitlines():
                    yield json.loads(line)

        geo.lean_rows = native_rows
        project = geo.Project(ids, native_rows(None, "edges", selector, files, scratch), set(pairs35))
        print(f"Read {len(project.entries)} project references", flush=True)
        witnesses, paths, path_ids, rows = {}, [None], {(): 0}, {}
        for mode, pairs in (("submitted", {}), ("replaced32", pairs32), ("replaced35", pairs35)):
            def survey(upper):
                net = project.reverse(pairs, upper)
                result = {root: [] for root in ROOTS}
                for target, excluded in queries:
                    trail = geo.readers(net, project.ids[target], {project.ids[name] for name in excluded})
                    for root in ROOTS:
                        result[root].append(geo.route(project, trail, project.ids[root]))
                return result

            low, high = survey(False), survey(True)
            rows[mode] = {}
            for root in ROOTS:
                if [len(p or ()) for p in low[root]] != [len(p or ()) for p in high[root]]:
                    raise ValueError(("Duplicate records change shortest path", mode, root))
                indices = []
                for path in low[root]:
                    key = tuple(path or ())
                    if key not in path_ids:
                        path_ids[key] = len(paths)
                        paths.append(path)
                    indices.append(path_ids[key])
                rows[mode][root] = indices
            witnesses[mode] = geo.confirm(None, scratch, project, [p for row in low.values() for p in row],
                                          pairs, files, owners, offsets, duplicates)
            print(mode, "joint distances", [len(p)-1 if p else None for p in low[ROOTS[0]]], witnesses[mode], flush=True)
    names = sorted({name for path in paths if path for name in path})
    idx = {name: i for i, name in enumerate(names)}
    support = [driver, audit, reader_source, args.packet / "check_october_release_closure.py",
               args.packet / "run_acceptance/audit.py", args.packet / "OctoberProofGraph.lean",
               *(sources / (name + ".lean") for name in NEW_MODULES)]
    receipt = {
        "status": "passed", "submission_commit": prior_receipt["submission_commit"],
        "module_count": len(files), "project_declarations": len(ids), "duplicate_names": len(duplicates),
        "differing_duplicate_projections": len(project.variants), "project_edges_first_record": len(project.entries),
        "joint32_routes_sha256": sha(prior), "kernel_logs": {"replaced32": log32, "replaced35": log35},
        "extra_replacements": targets, "queries_target_and_exclusions": queries, "exact_name_witnesses": witnesses,
        "rows": rows, "names": names, "paths": [None if path is None else [idx[n] for n in path] for path in paths],
        "checker_sha256": sha(Path(__file__)), "source_sha256": {
            (p.parent.name + "/" + p.name) if p.name == "audit.py" else p.name: sha(p) for p in support},
        "inverse_object_sha256": {name + ".olean": sha(args.source35 / (name + ".olean")) for name in NEW_MODULES},
    }
    args.output.write_text(json.dumps(receipt, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    main()
