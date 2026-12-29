"""Recheck the six static assessments using Git objects from the reviewed commit.

Run from a repository containing the object named below. No checkout of the
reviewed branch is needed. Does not run code from that object or invoke Lean.
"""

import csv
import hashlib
import io
import json
import re
import subprocess
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
HEAD = "5fa31f37472214c21bc8ca203415ab587ebfae4b"
# Review directory, project, proof modules excluding the entry, queries, tree.
PACKETS = (
    ("Transport", "n1/research/mass_gap_signed_transport_and_local_variation_20261229",
     38, 323, "daf56f277eadd0d247704f720c088a2d54c92790"),
    ("Pressure", "n1/research/mass_gap_charged_comparison_and_connected_expansion_20261229",
     53, 255, "2276aa2e4a5f10ccf7e3e3f1f752e93fe4337160"),
    ("Ward", "n1/research/mass_gap_coincident_and_separated_ward_measurements_20261229",
     57, 478, "6518d24a34586bdf70900dafe6103470fc721613"),
    ("Insertions", "n1/research/mass_gap_local_insertions_and_contact_bounds_20261229",
     43, 274, "add98445978872eb8aa554e19a7332c3e0bca29e"),
    ("Spectra", "n1/research/mass_gap_physical_pair_slots_and_boundary_spectra_20261229",
     37, 247, "3ba56ce0e5ea3d41e99109b671833fb1422d6593"),
    ("Endpoints", "n1/research/mass_gap_mass_flux_and_sharp_magnetic_readings_20261229",
     22, 111, "68fa22e6907b39d50fbe7378f082f9b2fdcafc9d"),
)


def check(test, context):
    if not test:
        raise ValueError(context)


def git(*args):
    return subprocess.check_output(["git", *args])


def inventory():
    raw = git("ls-tree", "-r", "-z", HEAD, "--", "lean", "n1")
    blobs = {}
    for pair in raw.rstrip(b"\0").split(b"\0"):
        hdr, path = pair.split(b"\t", 1)
        _, kind, oid = hdr.decode().split()
        if kind == "blob":
            blobs[path.decode()] = oid
    return blobs


def queries(data):
    return re.findall(r"^#print[ \t]+axioms[ \t]+([\w.']+)[ \t]*$", data.decode(), re.M)


def rows(data):
    return list(csv.DictReader(io.StringIO(data.decode()), delimiter="\t"))


def main():
    blobs = inventory()
    digest = {}
    checked = set()
    roots = {}
    total = Counter()
    with subprocess.Popen(["git", "cat-file", "--batch"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        def read(path):
            oid = blobs[path]
            process.stdin.write(oid.encode() + b"\n")
            process.stdin.flush()
            actual, kind, size = process.stdout.readline().split()
            check(actual.decode() == oid and kind == b"blob", path)
            data = process.stdout.read(int(size))
            check(len(data) == int(size) and process.stdout.read(1) == b"\n", path)
            check(hashlib.sha1(b"blob " + size + b"\0" + data).hexdigest() == oid, path)
            digest[oid] = hashlib.sha256(data).hexdigest()
            return data

        def matches(path, sha):
            if blobs[path] not in digest:
                read(path)
            check(digest[blobs[path]] == sha, path)
            checked.add(path)

        for name, project, modules, count, tree in PACKETS:
            review = HERE / name
            text = (review / "PEER_SCOPE.md").read_text(encoding="utf-8")
            check(all(x in text for x in (tree, HEAD, project)), name)
            check(git("rev-parse", HEAD + ":" + project).decode().strip() == tree, project)
            register = rows((review / "SOURCES.tsv").read_bytes())
            covered = set()
            for rec in register:
                path = rec["path"]
                check(rec["commit"] == HEAD and rec["blob"] == blobs[path], path)
                matches(path, rec["sha256"])
                covered.add(path)
            files = {p for p in blobs if p.startswith(project + "/")}
            check(files.issubset(covered), (name, sorted(files - covered)))
            lock = json.loads(read(project + "/sources.json"))
            local = {k: v for k, v in lock.items() if v["path"] in files}
            check(len(local) == modules + 1, name)
            check({v["path"] for v in local.values()} == {p for p in files if p.endswith(".lean")}, name)
            tips = set(local)
            pairs = []
            for key, item in lock.items():
                path = item["path"]
                matches(path, item["sha256"])
                check(set(item["imports"]) <= lock.keys(), key)
                tips.difference_update(item["imports"])
                if key in local:
                    check(path == project + "/" + key.replace(".", "/") + ".lean", key)
                    names = queries(read(path))
                    check(len(names) == item["prints"], key)
                    pairs.extend((target, key) for target in names)
                check(roots.setdefault(key, item["sha256"]) == item["sha256"], key)
            check(len(tips) == 1, tips)
            reached = set()
            todo = list(tips)
            while todo:
                key = todo.pop()
                if key not in reached:
                    reached.add(key)
                    todo.extend(lock[key]["imports"])
            check(reached == lock.keys(), name)
            table = rows(read(project + "/declarations.tsv"))
            check(sorted(pairs) == sorted((r["declaration"], r["module"]) for r in table), name)
            check(len(pairs) == len({a for a, _ in pairs}) == count, name)
            values = dict(files=len(files), proofs=modules, queries=count,
                          source_rows=len(register), locked_modules=len(lock))
            total.update(values)
            print(name, *values.values())
        process.stdin.close()
        check(process.wait() == 0, "cat-file")
    print("Total", *total.values())
    print("Distinct paths", len(checked), "distinct Lean modules", len(roots))
    print("PASS. Query sites identify the requesting module, not the declaring module.")


if __name__ == "__main__":
    main()
