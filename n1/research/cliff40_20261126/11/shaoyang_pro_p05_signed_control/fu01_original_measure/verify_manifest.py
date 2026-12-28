#!/usr/bin/env python3
"""Read-only provenance/scope check; no scientific or old replay is run."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / ".git").exists())


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    m = json.loads((HERE / "manifest.json").read_text())
    prefix = HERE.relative_to(ROOT).as_posix() + "/"
    assert m["output_directory"] + "/" == prefix
    for label, commit in m["commits"].items():
        assert re.fullmatch(r"[0-9a-f]{40}", commit), label
        assert git("rev-parse", commit + "^{commit}").decode().strip() == commit
    for x in m["inputs"]:
        obj = x["commit"] + ":" + x["path"]
        data = git("show", obj)
        assert sha(data) == x["sha256"], obj
        assert git("rev-parse", obj).decode().strip() == x["git_blob"], obj
    for x in m["outputs"]:
        p = HERE / x["path"]
        assert p.is_file() and p.parent == HERE, str(p)
        assert sha(p.read_bytes()) == x["sha256"], x["path"]
        assert len(p.read_bytes()) == x["bytes"], x["path"]
    listed = {x["path"] for x in m["outputs"]}
    actual = {p.name for p in HERE.iterdir() if p.is_file()} - {"manifest.json"}
    assert listed == actual, (listed ^ actual)
    for row in m["review_bindings"]:
        review = (HERE / row["review"]).read_text()
        for name in row["reviewed"]:
            digest = sha((HERE / name).read_bytes())
            assert digest in review, (row["review"], name, digest)
    for name in m["research_results"]:
        assert json.loads((HERE / name).read_text())["status"] == "PASS", name
    parent = m["commits"]["input_pr256"]
    subprocess.run(["git", "-C", str(ROOT), "merge-base", "--is-ancestor",
                    parent, "HEAD"], check=True)
    # Compare both committed and not-yet-committed tracked changes to the pin.
    changed = git("diff", "--name-only", parent, "--").decode().splitlines()
    assert all(x.startswith(prefix) for x in changed), changed
    modified_old = git("diff", "--name-only", "--diff-filter=MDR",
                       parent, "--").decode().splitlines()
    assert not modified_old, modified_old
    untracked = git("ls-files", "--others", "--exclude-standard").decode().splitlines()
    assert all(x.startswith(prefix) for x in untracked), untracked
    print(json.dumps({
        "status": "PASS",
        "input_blobs": len(m["inputs"]),
        "output_files": len(m["outputs"]),
        "review_bindings": len(m["review_bindings"]),
        "research_results": len(m["research_results"]),
        "scope": prefix,
        "preexisting_tracked_files_unchanged": True,
        "old_scientific_replays": 0,
        "index_gate": "STALE; intentionally deferred by user instruction",
        "scientific_proof_certification": False,
    }, indent=2))


if __name__ == "__main__":
    main()
