"""Recover every project route into the substituted absolute-integral theorem."""
import argparse
from array import array
from collections import defaultdict, deque
import hashlib
import importlib.util
import json
import mmap
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
utility = importlib.util.spec_from_file_location("run_acceptance_audit", HERE.parent / "run_acceptance/audit.py")
helper = importlib.util.module_from_spec(utility)
utility.loader.exec_module(helper)
LIBRARIES, compiled_imports, declarations = helper.LIBRARIES, helper.compiled_imports, helper.declarations

ORIGINAL = "YM.Stationary.absoluteGeode"
RECOVERY = "OctoberRecovery.Stationary.absoluteGeode"
POURING = "YM.Stationary.pouring"
MEASURED = "OctoberRecovery.Stationary.absolute_integral"
RADIAL = "OctoberRecovery.Stationary.radial_core"
SHELL = "OctoberRecovery.Stationary.lattice_shell_error"
SPECIAL = {"OctoberAbsoluteIntegral", "OctoberRadialCore"}


def batches(files):
    group, size = [], 0
    for p in sorted(files):
        new = p.stat().st_size
        if group and size + new > 50 * 2**20:
            yield group
            group, size = [], 0
        group.append(p)
        size += new
    if group:
        yield group


def word(data, offset):
    return struct.unpack_from("<Q", data, offset)[0]


def inventory(source_dirs, integral):
    files, ids, owners, offsets, duplicates = [], {}, array("I"), array("I"), defaultdict(list)
    seen, todo = set(), ["OctoberJointStationaryReplay", "OctoberAbsoluteIntegral"]
    while todo:
        mod = todo.pop()
        if mod in seen or mod.split(".", 1)[0] in LIBRARIES:
            continue
        seen.add(mod)
        relative = Path(*mod.split(".")).with_suffix(".olean")
        directories = [integral] if mod in SPECIAL else source_dirs
        found = list({d / relative for d in directories if (d / relative).is_file()})
        if len(found) != 1:
            raise ValueError(f"Expected one local object for {mod}, found {len(found)}")
        path = found[0]
        number = len(files)
        files.append(path)
        with path.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as data:
            todo.extend(sorted(compiled_imports(data)))
            base = word(data, 80)
            module = word(data, 88) - base
            names = word(data, module + 16) - base
            size = word(data, names + 8)
            if size != word(data, names + 16):
                raise ValueError("Invalid declaration header")
            for i in range(size):
                offset = word(data, names + 24 + 8 * i) - base
                if struct.unpack_from("<iHBB", data, offset) not in {(0, 32, 2, 1), (0, 32, 2, 2)}:
                    raise ValueError("Unsupported declaration name")
                key = word(data, offset + 24)
                if key in ids:
                    duplicates[ids[key]].append((number, offset))
                else:
                    ids[key] = len(ids)
                    owners.append(number)
                    offsets.append(offset)
    return files, ids, owners, offsets, duplicates


def lean_rows(lean, mode, selector, paths, scratch):
    inputs = scratch / "objects.txt"
    for group in batches(paths):
        inputs.write_text("".join(str(p.resolve()) + "\n" for p in group))
        check = subprocess.run([lean, "-j1", "--run", str(HERE / "ReadGeode.lean"),
                                mode, str(selector), str(inputs)], capture_output=True, text=True)
        if check.returncode:
            raise RuntimeError(check.stderr + check.stdout[-1500:])
        for line in check.stdout.splitlines():
            yield json.loads(line)


class Project:
    def __init__(self, ids, rows, selected):
        n = len(ids)
        self.names = [None] * n
        self.ids = {}
        self.starts = array("i", [-1]) * n
        self.sizes = array("I", [0]) * n
        self.entries = array("I")
        self.variants, self.types = {}, {}
        for key, (name, (ty, full)) in rows:
            idx = ids[int(key)]
            new = array("I", sorted(ids[int(k)] for k in full))
            if self.names[idx] is None:
                self.names[idx] = name
                self.ids[name] = idx
                self.starts[idx], self.sizes[idx] = len(self.entries), len(new)
                self.entries.extend(new)
            elif self.names[idx] != name:
                raise ValueError("Distinct declaration names share a hash")
            else:
                first = self.edges(idx)
                if first != new:
                    low, high = self.variants.setdefault(idx, (set(first), set(first)))
                    low.intersection_update(new)
                    high.update(new)
            if name in selected:
                typed = {ids[int(k)] for k in ty}
                if self.types.setdefault(idx, typed) != typed:
                    raise ValueError(f"Duplicate selected theorem types differ at {name}")
        if len(self.ids) != n or None in self.names:
            raise ValueError("Incomplete or ambiguous names")

    def edges(self, idx):
        start = self.starts[idx]
        return self.entries[start:start + self.sizes[idx]]

    def reverse(self, pairs, upper):
        replace = {self.ids[n]: (self.types[self.ids[n]] | {self.ids[a]}) for n, a in pairs.items()}
        overlay = {i: edges[int(upper)] for i, edges in self.variants.items()} | replace
        overlay = {i: sorted(edges) for i, edges in overlay.items()}

        def arcs(i):
            return overlay[i] if i in overlay else self.edges(i)

        n = len(self.names)
        counts = array("I", [0]) * n
        for i in range(n):
            for d in arcs(i):
                counts[d] += 1
        offsets = array("I", [0])
        for count in counts:
            offsets.append(offsets[-1] + count)
        cursor = array("I", offsets)
        reverse = array("I", [0]) * offsets[-1]
        for i in range(n):
            for d in arcs(i):
                reverse[cursor[d]] = i
                cursor[d] += 1
        return offsets, reverse


def readers(graph, dest, avoid=()):
    offsets, edges = graph
    next_step = array("i", [-1]) * (len(offsets) - 1)
    next_step[dest] = dest
    todo = deque([dest])
    while todo:
        v = todo.popleft()
        for src in edges[offsets[v]:offsets[v + 1]]:
            if next_step[src] == -1 and src not in avoid:
                next_step[src] = v
                todo.append(src)
    return next_step


def route(graph, trail, start):
    if trail[start] == -1:
        return None
    path = [graph.names[start]]
    while start != trail[start]:
        start = trail[start]
        path.append(graph.names[start])
    return path


def join(head, tail):
    if head is None or tail is None:
        return None
    path = head[:-1] + tail
    if head[-1] != tail[0] or len(set(path)) != len(path):
        raise ValueError("Joined witness is not a simple path")
    return path


def survey(project, roots, pairs, upper):
    graph = project.reverse(pairs, upper)
    ids = project.ids
    o, a, g = (ids[n] for n in [POURING, pairs[POURING], ORIGINAL])
    plain = readers(graph, g)
    through = readers(graph, o, {g})
    bypass = readers(graph, g, {o, a})
    pouring_tail = route(project, plain, o)
    paths = {}
    for root in roots:
        i = ids[root]
        paths[root] = {"geode": route(project, plain, i),
                       "via_pouring": join(route(project, through, i), pouring_tail),
                       "avoids_both_pouring_names": route(project, bypass, i)}
    offsets, edges = graph
    direct = sorted({project.names[n] for n in edges[offsets[g]:offsets[g+1]]})
    suffix = {}
    if ORIGINAL in pairs:
        alternate = readers(graph, ids[RECOVERY], {g})
        if any(alternate[ids[r]] != -1 for r in roots) or plain[ids[RECOVERY]] != -1:
            raise ValueError("Geode cut or independence failed")
        for target in (MEASURED, RADIAL, SHELL):
            prefix = route(project, readers(graph, ids[MEASURED]), ids[RECOVERY])
            tail = route(project, readers(graph, ids[target]), ids[MEASURED])
            suffix[target] = join([ORIGINAL, RECOVERY], join(prefix, tail))
            if suffix[target] is None or {POURING, pairs[POURING]}.intersection(suffix[target]):
                raise ValueError(f"Missing independent integral supplier {target}")
    return paths, direct, suffix


def name_parts(data, offset):
    base, parts = word(data, 80), []
    while True:
        tag, piece = data[offset + 7], word(data, offset + 16)
        if tag == 1:
            string = piece - base
            parts.append((False, data[string + 32:string + 31 + word(data, string + 8)].decode()))
        elif tag == 2 and piece % 2:
            parts.append((True, str(piece // 2)))
        else:
            raise ValueError("Unsupported witness name component")
        pointer = word(data, offset + 8)
        if pointer == 1:
            return list(reversed(parts))
        offset = pointer - base


def confirm(lean, scratch, project, paths, pairs, files, owners, offsets, duplicates):
    wanted = {n for path in paths if path for n in path}
    by_file = defaultdict(list)
    for n in wanted:
        idx = project.ids[n]
        for i, offset in [(owners[idx], offsets[idx]), *duplicates.get(idx, [])]:
            by_file[files[i]].append((n, offset))
    parts = {}
    for p, rows in by_file.items():
        with p.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
            for n, offset in rows:
                value = name_parts(data, offset)
                if parts.setdefault(n, value) != value:
                    raise ValueError("Ambiguous witness name")
    selector = scratch / "exact-names.json"
    selector.write_text(json.dumps(sorted(parts.items())))
    exact = defaultdict(list)
    for n, (ty, deps) in lean_rows(lean, "confirm", selector, by_file, scratch):
        exact[n].append(set(ty) | {pairs[n]} if n in pairs else set(deps))
    if set(exact) != wanted:
        raise ValueError("Missing witness declarations")
    edges = {(a, b) for path in paths if path for a, b in zip(path, path[1:])}
    if any(any(b not in row for row in exact[a]) for a, b in edges):
        raise ValueError("A witness edge failed exact Lean name comparison")
    return {"declarations": len(wanted), "objects": len(by_file), "edges": len(edges)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("submission", "review_objects", "joint_objects", "integral_objects", "output"):
        ap.add_argument(arg, type=Path)
    ap.add_argument("--lean", default="lean")
    args = ap.parse_args()
    public, stationary = declarations()
    pairs22 = public | stationary
    pairs23 = pairs22 | {ORIGINAL: RECOVERY}
    roots = list(public) + list(public.values())
    artifact = (HERE / "ReadGeode.lean").read_text()
    fold = (HERE.parent / "OctoberProofGraph.lean").read_text()
    if fold[fold.index("private partial def projectionOwners"):fold.index("structure Reverse")].strip() not in artifact:
        raise ValueError("Reader dependency fold differs from the replay driver")
    files, hashes, owners, offsets, duplicate = inventory(
        [args.submission / ".lake/build/lib/lean", args.review_objects, args.joint_objects], args.integral_objects)
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp)
        selector = scratch / "hashes.txt"
        selector.write_text("".join(f"{h}\n" for h in hashes))
        project = Project(hashes, lean_rows(args.lean, "edges", selector, files, scratch), set(pairs23))
        checks = []
        for pairs in [pairs22, pairs23]:
            low, high = [survey(project, roots, pairs, upper) for upper in (False, True)]
            if low[1:] != high[1:]:
                raise ValueError("Duplicate records affect a supplier witness")
            for n in roots:
                for col, path in low[0][n].items():
                    larger = high[0][n][col]
                    if bool(path) != bool(larger) or (path and len(path) != len(larger)):
                        raise ValueError(f"Duplicate records affect {n} {col}")
            checks.append(low)
        original, switched = checks
        if original[:2] != switched[:2]:
            raise ValueError("The substitution changed paths leading to its own declaration")
        paths, direct, suffix = switched
        for row in paths.values():
            for prefix in row.values():
                for tail in suffix.values():
                    join(prefix, tail)
        table = [None]
        def index(path):
            if path not in table:
                table.append(path)
            return table.index(path)
        rows = {r: {c: index(p) for c, p in paths[r].items()} for r in roots}
        tails = {target: index(path) for target, path in suffix.items()}
        evidence = confirm(args.lean, scratch, project, table, pairs23, files, owners, offsets, duplicate)
    counts = {label: {c: sum(paths[n][c] is not None for n in group) for c in paths[roots[0]]}
              for label, group in [("published", public.keys()), ("reconstructed", public.values())]}
    inputs = [HERE / "audit.py", HERE / "ReadGeode.lean", HERE.parent / "run_acceptance/audit.py",
              HERE.parent / "OctoberProofGraph.lean", HERE.parent / "OctoberStationaryAncestry.lean",
              HERE.parent / "OctoberAbsoluteIntegral.lean", HERE.parent / "OctoberRadialCore.lean",
              HERE.parent / "OctoberMomentumShell.lean",
              HERE.parent / "OctoberAdvertisedRootsAudit.lean", HERE.parent / "check_october_release_closure.py"]
    result = {"status": "passed", "scope": "direct project object dependencies", "local_modules": len(files),
              "project_declarations": len(project.names), "duplicate_names": len(duplicate),
              "differing_duplicate_projections": len(project.variants), "counts": counts,
              "original_readers": direct, "original_separates_recovered_proof_from_all_roots": True,
              "geode_prefixes_equal_before_and_after_substitution": True, "exact_witness_check": evidence,
              "code_sha256": {str(p.relative_to(HERE.parent)): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs},
              "root_path_indices": rows, "new_supplier_suffix_indices": tails, "paths": table}
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print("PASS", counts, evidence, flush=True)


if __name__ == "__main__":
    main()
