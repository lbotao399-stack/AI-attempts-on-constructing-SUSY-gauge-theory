"""Verify the four historical registers and every local citation. Full git clone."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from subprocess import check_output


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = "be0a820e926e307720f61c164ce2765f77c87081"
LEDGER = "e39c7d74f1c539a5c70718b99a474a68bf8badbf0271f85dffbc466b1c5f979f"
NOTES = ("reference", "assembly", "feedback", "columns", "normalization")
CHANGES = {
    "overlap_occupied_integrand_dec24.md": "dc0a6858fefc82611ae90ddf0666941a96b87f26",
    "overlap_spin_gaussian_dec25.md": "d928714631d228c9f7c653b5649044e2c7004376",
}
REGISTER = "1a55ca2340e893d7d2e505d1802efdc0397faa1646662f9499d27fcd88cc1bc6"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def git(*args, data=b""):
    return check_output(["git", "--no-replace-objects", *args], input=data, cwd=ROOT)


def ids(queries):
    request = "".join(q + "\n" for q in queries)
    lines = git("cat-file", "--batch-check", data=request.encode()).decode().splitlines()
    require(len(queries) == len(lines), "incomplete blob list")
    out = {}
    for q, answer in zip(queries, lines):
        require(re.fullmatch(r"[0-9a-f]{40} blob \d+", answer), (q, answer))
        out[q] = answer.split()[0]
    return out


def cited():
    external = set()
    links = 0
    for name in NOTES:
        doc = (HERE / (name + ".md")).read_text(encoding="utf-8")
        for link in re.findall(r"\]\(([^)\s]+)\)", doc):
            if link.startswith("https://"):
                continue
            dest = (HERE / link.split("#", 1)[0]).resolve()
            require(dest.is_file(), link)
            links += 1
            if dest.parent != HERE:
                external.add(dest.relative_to(ROOT).as_posix())
    return external, links


def verify():
    ledger = git("cat-file", "blob", BASE + ":n1/milestones/ledger.json")
    require(sha256(ledger).hexdigest() == LEDGER, "wrong historical ledger")
    data = json.loads(ledger)
    require(data["map_version"] == "1.40.0", "wrong map")
    items = {"C14": 26, "C16": 38, "C17": 49, "C18": 26}
    edges = [(m["id"], e["source"]) for m in data["milestones"] if m["id"] in items
             for e in m["routes"]["adjoint_overlap"]["closure_evidence"]]
    require(Counter(k for k, _ in edges) == items, "closure counts")
    keys = sorted({src for _, src in edges})
    paths = {key.partition(":")[2]: key for key in keys}
    require(len(keys) == len(paths) == 92, "source count")
    evidence = {e["id"]: e["blob_sha"] for e in data["evidence"]}
    docpaths, links = cited()
    extras = sorted(docpaths - paths.keys())
    require(len(extras) == 12, extras)
    queries = keys + [BASE + ":" + path for path in sorted(set(paths) | docpaths)]
    hashes = ids(queries)
    warnings = set()
    for path, key in paths.items():
        before, updated = hashes[key], hashes[BASE + ":" + path]
        require(before == evidence[key], key)
        if before == updated:
            continue
        name = Path(path).name
        require(CHANGES.get(name) == updated, path)
        warnings.add(name)
        lines = git("cat-file", "blob", updated).splitlines(keepends=True)
        require(b"erratum" in lines[2] and lines[3] == b"\n", path)
        require(b"".join(lines[:2] + lines[4:]) == git("cat-file", "blob", before), path)
    require(warnings == CHANGES.keys(), warnings)
    digest = sha256("".join(q + "\0" + hashes[q] + "\n" for q in queries).encode()).hexdigest()
    require(REGISTER == digest, digest)
    print(f"PASS {len(edges)} closure references, {len(keys)} original blobs, "
          f"{len(warnings)} warning insertions, {len(extras)} supplements")
    print(f"PASS {links} local links in the five calculations, {len(docpaths)} external paths")
    print("register", digest)


if __name__ == "__main__":
    verify()
