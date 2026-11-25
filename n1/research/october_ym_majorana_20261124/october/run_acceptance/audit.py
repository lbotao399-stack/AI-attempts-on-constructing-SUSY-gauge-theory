"""Trace the run and acceptance suppliers in the pinned October project objects."""
import argparse
from collections import defaultdict, deque
import hashlib
import json
import mmap
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
from check_october_release_closure import compiled_imports

LIBRARIES = {"Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Qq", "Aesop",
             "ProofWidgets", "ImportGraph", "LeanSearchClient", "Plausible", "Cli"}
LAST = {"YM.Independent.constructionRun": "OctoberRecovery.source_run_selection",
        "YMReview.Acceptance.accepted_of_source": "OctoberRecovery.accepted_from_source_witness"}


def pairs_in(source, begin, end):
    section = source.split(begin, 1)[1].split(end, 1)[0]
    return {orig: alt for alt, orig in re.findall(r"\(\x60\x60([\w.]+),\s*\x60\x60([\w.]+)\)", section)}


def declarations():
    advertised = (HERE.parent / "OctoberAdvertisedRootsAudit.lean").read_text()
    public = pairs_in(advertised, "def pairs ", "def committee ")
    committee = pairs_in(advertised, "def committee ", "set_option ")
    stationary = pairs_in((HERE.parent / "OctoberStationaryAncestry.lean").read_text(),
                          "def lower ", "/-")
    if (len(public), len(committee), len(stationary)) != (17, 2, 3):
        raise ValueError("Unexpected recovery pairs")
    return public | committee, stationary


def closure(seeds, edges):
    visited = set(seeds)
    queue = deque(visited)
    while queue:
        for target in edges.get(queue.popleft(), ()):
            if target not in visited:
                visited.add(target)
                queue.append(target)
    return visited


def object_header(path, wanted, suffixes):
    """Read this pinned format's import names, declaration-name hashes and selected full names."""
    with path.open("rb") as handle, mmap.mmap(handle.fileno(), 0, access=mmap.ACCESS_READ) as data:
        imports = compiled_imports(data)

        def word(offset):
            return struct.unpack_from("<Q", data, offset)[0]

        def header(offset):
            return struct.unpack_from("<iHBB", data, offset)

        def label(offset):
            string = word(offset + 16) - base
            if header(string) != (0, 1, 0, 249):
                raise ValueError(f"Unexpected name string in {path}")
            return data[string + 32:string + 31 + word(string + 8)]

        base = word(80)
        module = word(88) - base
        array = word(module + 16) - base
        size = word(array + 8)
        if header(array) != (0, 1, 0, 246) or size != word(array + 16):
            raise ValueError(f"Invalid declaration-name array in {path}")
        hashes, hits = set(), set()
        for i in range(size):
            pointer = word(array + 24 + 8 * i)
            offset = pointer - base
            shape = header(offset)
            if shape not in {(0, 32, 2, 1), (0, 32, 2, 2)}:
                raise ValueError(f"Unsupported declaration name in {path}")
            hashes.add(word(offset + 24))
            if shape[-1] != 1 or label(offset) not in suffixes:
                continue
            labels = []
            while pointer != 1:
                offset = pointer - base
                if header(offset) != (0, 32, 2, 1):
                    break
                labels.append(label(offset))
                pointer = word(offset + 8)
            else:
                name = b".".join(reversed(labels)).decode()
                if name in wanted:
                    hits.add(name)
        return imports, hashes, hits


def project_graph(inputs, pairs):
    wanted = set(pairs) | set(pairs.values())
    suffixes = {n.rsplit(".", 1)[1].encode() for n in wanted}
    paths, owners, first, repeated = {}, defaultdict(set), {}, defaultdict(set)
    readers = defaultdict(set)
    todo = ["OctoberJointStationaryReplay"]
    while todo:
        module = todo.pop()
        if module in paths or module.split(".", 1)[0] in LIBRARIES:
            continue
        relative = Path(*module.split(".")).with_suffix(".olean")
        found = [directory / relative for directory in inputs if (directory / relative).is_file()]
        if len(found) != 1:
            raise ValueError(f"Expected one local object for {module}, found {len(found)}")
        paths[module] = found[0]
        imports, hashes, names = object_header(found[0], wanted, suffixes)
        for n in names:
            owners[n].add(module)
        for key in hashes:
            previous = first.setdefault(key, module)
            if previous != module:
                repeated[key].update((previous, module))
        for dep in imports:
            readers[dep].add(module)
            todo.append(dep)
    if set(owners) != wanted or any(len(v) != 1 for v in owners.values()):
        raise ValueError("A selected declaration has a missing or ambiguous owner")
    for group in repeated.values():
        for module in group:
            readers[module].update(group)
    return paths, readers, {n: next(iter(v)) for n, v in owners.items()}, len(repeated)


def read_edges(lean, selected):
    with tempfile.TemporaryDirectory() as tmp:
        filelist = Path(tmp) / "objects.txt"
        filelist.write_text("".join(f"{p}\n" for p in selected))
        checked = subprocess.run([lean, "-j1", "--run", str(HERE / "ReadRoutes.lean"), str(filelist)],
                                 text=True, capture_output=True)
    if checked.returncode:
        raise RuntimeError(checked.stderr + checked.stdout[-2000:])
    records, duplicate = {}, set()
    for line in checked.stdout.splitlines():
        n, (ty, full) = json.loads(line)
        row = (tuple(sorted(ty)), tuple(sorted(full)))
        if n in records:
            if records[n] != row:
                raise ValueError(f"Duplicate projected declaration differs at {n}")
            duplicate.add(n)
        records[n] = row
    statements = {}
    for original, alt in LAST.items():
        pattern = rf"^MATCH {re.escape(original)} {re.escape(alt)} alpha=true names_and_metadata=(true|false)$"
        hit = re.findall(pattern, checked.stderr, re.M)
        if len(hit) != 1:
            raise ValueError(f"Missing type identity for {original}")
        statements[original] = {"alpha_equal": True, "equal_including_metadata": hit[0] == "true"}
    return records, sorted(duplicate), statements


def path_to(graph, substitutions, root, target, avoid=None):
    todo, parents = deque([root]), {root: None}
    while todo:
        n = todo.popleft()
        if n == target:
            path = []
            while n is not None:
                path.append(n)
                n = parents[n]
            return list(reversed(path))
        if n not in graph:
            continue
        ty, full = graph[n]
        edges = (*ty, substitutions[n]) if n in substitutions else full
        for dep in edges:
            if dep != avoid and dep not in parents:
                parents[dep] = n
                todo.append(dep)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path)
    parser.add_argument("review_objects", type=Path)
    parser.add_argument("recovery_objects", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    roots, stationary = declarations()
    allpairs = roots | stationary | LAST
    sources = [args.submission / ".lake/build/lib/lean", args.review_objects, args.recovery_objects]
    manifest = (args.submission / "verification/joint-headlines.txt").read_text().splitlines()
    if manifest != list(roots)[:17] or len(allpairs) != 24:
        raise ValueError("Unexpected pinned headline list or replacement pairs")
    reader = (HERE / "ReadRoutes.lean").read_text()
    reference = (HERE.parent / "OctoberProofGraph.lean").read_text()
    start = reference.index("private partial def projectionOwners")
    shared = reference[start:reference.index("structure Reverse", start)].strip()
    if shared not in reader:
        raise ValueError("The object reader differs from the kernel replay's dependency fold")
    files, readers, owners, repeated = project_graph(sources, allpairs)
    modes = {"submitted": {}, "replaced22": roots | stationary, "replaced24": allpairs}
    seeds = {owners[n] for n in [*LAST, *LAST.values()]}
    selected = {}
    for mode, subs in modes.items():
        augmented = {m: set(v) for m, v in readers.items()}
        for original, alternate in subs.items():
            augmented.setdefault(owners[alternate], set()).add(owners[original])
        selected[mode] = closure(seeds, augmented)
    keep = set.union(*selected.values())
    ordered = sorted(keep)
    records, duplicates, statements = read_edges(args.lean, [files[m] for m in ordered])
    for original, alt in LAST.items():
        if path_to(records, {}, alt, original) is not None:
            raise ValueError(f"{alt} uses its original")
    paths = [None]
    columns = [(n, avoid) for orig, alt in LAST.items() for n, avoid in
               [(orig, None), (alt, None), (alt, orig)]]
    rows, counts = {}, {}
    for mode, subs in modes.items():
        row = {}
        for root in roots:
            values = []
            for supplier, avoid in columns:
                path = path_to(records, subs, root, supplier, avoid)
                if path not in paths:
                    paths.append(path)
                values.append(paths.index(path))
            row[root] = values
        rows[mode] = row
        counts[mode] = [sum(v[j] != 0 for v in row.values()) for j in range(len(columns))]
    program_files = [HERE / "audit.py", HERE / "ReadRoutes.lean", HERE.parent / "OctoberProofGraph.lean",
                     HERE.parent / "check_october_release_closure.py", HERE.parent / "OctoberAdvertisedRootsAudit.lean",
                     HERE.parent / "OctoberStationaryAncestry.lean"]
    hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in program_files}
    result = {"status": "passed", "program_sha256": hashes, "scope": "local serialized declaration graphs",
              "headline_roots": len(roots), "local_modules": len(files),
              "duplicate_name_hashes": repeated, "pertinent_modules": {k: len(v) for k, v in selected.items()},
              "unique_pertinent_declarations": len(records), "duplicate_relevant_declarations": duplicates,
              "theorem_types": statements, "replacement_proofs_reach_their_own_original": False,
              "columns": [{"supplier": s, "avoid": a} for s, a in columns], "counts": counts,
              "root_path_indices": rows, "paths": paths}
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print("PASS", counts, "receipt_sha256=" + hashlib.sha256(args.output.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
