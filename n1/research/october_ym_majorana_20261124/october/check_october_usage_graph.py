"""Check the original October usage witnesses against individual public project objects."""

import argparse
from collections import defaultdict
import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def file_hash(path):
    token = sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            token.update(block)
    return token.hexdigest()


def hash_names(names):
    return sha256(("".join(n + "\n" for n in names)).encode()).hexdigest()


def batches(rows):
    group, size = [], 0
    for weight, value in rows:
        if group and size + weight > 24 * 1024**2:
            yield group
            group, size = [], 0
        group.append(value)
        size += weight
    if group:
        yield group


def records(command, lines):
    # File input and pipe output let the producer and consumer advance independently.
    with tempfile.TemporaryFile(mode="w+", encoding="utf8") as f:
        for fields in lines:
            f.write("\t".join(fields) + "\n")
        f.seek(0)
        with subprocess.Popen(command, stdin=f, stdout=subprocess.PIPE, text=True, encoding="utf8") as p:
            try:
                for line in p.stdout:
                    yield line.removesuffix("\n").split("\t")
                require(p.wait() == 0, f"object reader failed: {command}")
            finally:
                if p.poll() is None:
                    p.terminate()
                    p.wait()


def check_graph(objects, verification, reader):
    original = json.loads(Path(__file__).with_name("october_original_source_audit_replay.json").read_text())
    hashes = original["programs"]["verification/Usage"]["tables"]
    decl_file = verification / "declaration-usage.tsv"
    mod_file = verification / "module-usage.tsv"
    require(file_hash(mod_file) == hashes["module_usage"]["release_sha256"], "module table hash")
    decl_hash = file_hash(decl_file)
    require(decl_hash in {hashes["declaration_usage"][k] for k in ("release_sha256", "reproduced_sha256")},
            "declaration table hash")
    root_file = verification / "joint-headlines.txt"
    require(file_hash(root_file) == original["pinned_input_files_sha256"]["verification/joint-headlines.txt"],
            "headline manifest hash")
    roots = set(root_file.read_text().splitlines())
    with mod_file.open() as f:
        mods = {row["module"] for row in csv.DictReader(f, delimiter="\t")}
    owner, outside, parents = {}, set(), {}
    with decl_file.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            key, status = row["declaration"], row["status"]
            if status == "outside":
                outside.add(key)
                continue
            owner[key] = row["module"]
            if status == "used":
                parents[key] = row["immediate_user"]
            else:
                require(status == "headline" and key in roots and not row["immediate_user"], key)
    used = set(owner)
    require(set(parents) == used - roots and not used & outside, "usage partition")
    reached = set(roots)
    expected = defaultdict(set)
    for child, parent in parents.items():
        expected[parent].add(child)
        path, n = set(), child
        while n not in reached:
            require(n not in path and n in parents, f"invalid parent chain at {n}")
            path.add(n)
            n = parents[n]
        reached.update(path)
    require(reached == used, "rooted parent paths")

    sizes = {m: (objects / (m.replace(".", "/") + ".olean")).stat().st_size for m in mods}
    imports, constants = {}, {}
    for group in batches((sizes[m], m) for m in sorted(mods)):
        for mode, mod, *fields in records([reader, "--inventory", objects], ([m] for m in group)):
            if mode == "imports":
                imports[mod] = [m for m in fields if m in mods]
            else:
                require(mode == "declarations", mode)
                constants[mod] = [field for field in fields if field[1:] in used]
    # Lean appends each imported module after its imports, in their serialized order.
    order, seen = [], set()
    stack = [("ConcreteSU2", False)]
    while stack:
        mod, closing = stack.pop()
        if closing:
            order.append(mod)
        elif mod not in seen:
            seen.add(mod)
            stack.append((mod, True))
            stack.extend((m, False) for m in reversed(imports[mod]))
    require(set(order) == mods and len(order) == len(mods), "project import closure")

    first, last, kinds, repeated = {}, {}, {}, {}
    for mod in order:
        for field in constants.pop(mod):
            kind, key = field[0], field[1:]
            first.setdefault(key, mod)
            if kind == "X":  # Extra name indexes have an owner and supply no ConstantInfo.
                continue
            if key in last:
                require(kinds[key] == kind == "T", f"unexpected duplicate kind at {key}")
                repeated.setdefault(key, [last[key]]).append(mod)
            last[key], kinds[key] = mod, kind
    require(first == owner and set(last) == used, "serialized first owners or missing definitions")
    pairs = [(chain[0], later, key) for key, chain in repeated.items() for later in chain[1:]]
    different_bodies = defaultdict(list)
    for group in batches((sizes[a] + sizes[b], (a, b, k)) for a, b, k in pairs):
        output = records([reader, "--duplicates", objects], group)
        for a, b, key in group:
            row = next(output)
            require(row[:3] == [key, a, b] and row[3:] in (["true"], ["false"]), key)
            if row[3] == "false":
                different_bodies[key].append(b)
        require(next(output, None) is None, "unexpected duplicate comparison output")

    effective = defaultdict(list)
    for key, mod in last.items():
        effective[mod].append(key)
    covered, boundary = set(), set()
    within, external, witnesses = 0, 0, 0
    for group in batches((sizes[m], m) for m in sorted(effective)):
        for key, *refs in records([reader, objects], ((m, n) for m in group for n in effective[m])):
            require(key in used and key not in covered, f"unknown or repeated declaration: {key}")
            covered.add(key)
            refs = set(refs)
            require(not refs & outside, f"outside project dependency of {key}: {refs & outside}")
            witness = expected.get(key, set())
            require(witness <= refs, f"missing printed proof edge from {key}: {witness - refs}")
            witnesses += len(witness)
            other = refs - used
            boundary.update(other)
            external += len(other)
            within += len(refs) - len(other)
    require(covered == used and witnesses == len(parents), "incomplete object scan")
    example = "YM.RG.leftDerivs.eq_def"
    return {
        "source_revision": original["source_revision"], "declaration_table_sha256": decl_hash,
        "project_import_order_sha256": hash_names(order), "project_modules": len(order),
        "root_count": len(roots), "first_owners_verified": len(first),
        "repeated_used_theorem_names": len(repeated), "repeated_theorem_records": len(pairs) + len(repeated),
        "same_statement_comparisons": len(pairs),
        "proof_bodies_different_from_first": sum(map(len, different_bodies.values())),
        "differing_proof_providers": dict(different_bodies),
        "ordered_providers_of_YM.RG.leftDerivs.eq_def": repeated[example],
        "objects_supplying_effective_used_records": len(effective), "project_declarations_used": len(used),
        "project_declarations_outside": len(outside), "external_boundary_names": len(boundary),
        "distinct_project_edges": within, "distinct_edges_to_external_names": external,
        "actual_parent_edges_to_a_headline": witnesses, "verified_root_reachability_and_project_closure": True,
        "sorted_used_names_sha256": hash_names(sorted(used)),
        "sorted_external_names_sha256": hash_names(sorted(boundary)),
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("project_objects", type=Path)
    p.add_argument("verification", type=Path, help="directory containing the two TSV files and joint-headlines.txt")
    p.add_argument("reader", type=Path, help="compiled ReadOctoberUsageEdges executable")
    p.add_argument("output", type=Path)
    args = p.parse_args()
    result = check_graph(args.project_objects.resolve(), args.verification.resolve(), args.reader.resolve())
    result["reader_source_sha256"] = file_hash(Path(__file__).with_name("ReadOctoberUsageEdges.lean"))
    result["checker_source_sha256"] = file_hash(Path(__file__))
    args.output.write_text(json.dumps(result, indent=2) + "\n")
