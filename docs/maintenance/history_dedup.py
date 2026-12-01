#!/usr/bin/env python3
"""Measure and plan a lossless de-duplication of milestone-map history (MT-07).

Each map revision copies the previous `n1/milestones/history/` into its own
snapshot, so older versions recur at nesting depth 2, 3, 4, ...  This tool
reads a history directory, keeps one canonical copy per byte-identical file
(shallowest path, then lexicographic) and writes a manifest from which every
original path is restored byte for byte.  It never modifies the input tree.
Whether to migrate is the scoring owner's decision (README.md, MT-07).

    python3 -I -B history_dedup.py report  HISTORY_DIR
    python3 -I -B history_dedup.py plan    HISTORY_DIR MANIFEST.json
    python3 -I -B history_dedup.py dedup   HISTORY_DIR MANIFEST.json OUT_DIR   # canonical files only
    python3 -I -B history_dedup.py restore DEDUP_DIR   MANIFEST.json OUT_DIR   # full nested tree
    python3 -I -B history_dedup.py verify  HISTORY_DIR OTHER_DIR               # byte-identical trees
"""

import collections
import hashlib
import json
import os
import shutil
import sys


def scan(root):
    rows = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames.sort()
        for name in sorted(filenames):
            full = os.path.join(dirpath, name)
            rel = os.path.relpath(full, root).replace(os.sep, "/")
            with open(full, "rb") as fh:
                data = fh.read()
            rows.append({"path": rel, "size": len(data), "sha256": hashlib.sha256(data).hexdigest()})
    return rows


def depth(path):
    return path.split("/").count("history")


def plan(rows):
    groups = collections.defaultdict(list)
    for r in rows:
        groups[r["sha256"]].append(r["path"])
    canonical = {h: min(paths, key=lambda p: (depth(p), p.count("/"), p)) for h, paths in groups.items()}
    files = [{"path": r["path"], "sha256": r["sha256"], "size": r["size"],
              "canonical": canonical[r["sha256"]]} for r in rows]
    return {
        "schema": "susy-history-dedup-v1",
        "files": len(rows),
        "bytes": sum(r["size"] for r in rows),
        "unique_blobs": len(groups),
        "unique_bytes": sum(next(r["size"] for r in rows if r["sha256"] == h) for h in groups),
        "entries": files,
    }


def report(root):
    rows = scan(root)
    p = plan(rows)
    hist = collections.Counter(depth(r["path"]) + 1 for r in rows)
    out = {
        "files": p["files"],
        "bytes": p["bytes"],
        "unique_blobs": p["unique_blobs"],
        "unique_bytes": p["unique_bytes"],
        "redundant_bytes": p["bytes"] - p["unique_bytes"],
        "redundant_fraction": round(1 - p["unique_bytes"] / p["bytes"], 4) if p["bytes"] else 0,
        "files_by_history_nesting_depth": dict(sorted(hist.items())),
        "top_level_snapshots": sorted(e for e in os.listdir(root) if os.path.isdir(os.path.join(root, e))),
    }
    return out


def copy(src, dst):
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    shutil.copyfile(src, dst)


def main(argv):
    if len(argv) < 2:
        sys.exit(__doc__)
    cmd, args = argv[1], argv[2:]
    if cmd == "report" and len(args) == 1:
        print(json.dumps(report(args[0]), indent=1))
    elif cmd == "plan" and len(args) == 2:
        p = plan(scan(args[0]))
        with open(args[1], "w", encoding="utf-8") as fh:
            json.dump(p, fh, indent=1, sort_keys=True)
            fh.write("\n")
        print(json.dumps({k: v for k, v in p.items() if k != "entries"}, indent=1))
    elif cmd == "dedup" and len(args) == 3:
        manifest = json.load(open(args[1], encoding="utf-8"))
        for e in manifest["entries"]:
            if e["path"] == e["canonical"]:
                copy(os.path.join(args[0], e["path"]), os.path.join(args[2], e["path"]))
        print("canonical files written:", sum(1 for e in manifest["entries"] if e["path"] == e["canonical"]))
    elif cmd == "restore" and len(args) == 3:
        manifest = json.load(open(args[1], encoding="utf-8"))
        for e in manifest["entries"]:
            src = os.path.join(args[0], e["canonical"])
            with open(src, "rb") as fh:
                if hashlib.sha256(fh.read()).hexdigest() != e["sha256"]:
                    sys.exit("hash mismatch at canonical " + e["canonical"])
            copy(src, os.path.join(args[2], e["path"]))
        print("restored files:", len(manifest["entries"]))
    elif cmd == "verify" and len(args) == 2:
        a = {r["path"]: r["sha256"] for r in scan(args[0])}
        b = {r["path"]: r["sha256"] for r in scan(args[1])}
        if a != b:
            missing = sorted(set(a) - set(b))[:5]
            extra = sorted(set(b) - set(a))[:5]
            changed = sorted(p for p in set(a) & set(b) if a[p] != b[p])[:5]
            sys.exit("trees differ: missing {} extra {} changed {}".format(missing, extra, changed))
        print("identical:", len(a), "files")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv)
