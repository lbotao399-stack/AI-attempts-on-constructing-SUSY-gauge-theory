"""Verify the historical import from Git objects without executing packet code."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def lines(*args):
    return git(*args).decode().splitlines()


def delta(old, new):
    rows = lines("diff", "--raw", "--no-renames", "--no-abbrev", old, new)
    return {path: spec.split() for row in rows for spec, path in [row.split("\t")]}


def check():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    data = json.loads((HERE / "pr_archive.json").read_bytes())
    base = data["integrationBase"]
    expected = set(range(240, 262)) - {253}
    assert [p["number"] for p in data["packets"]] == sorted(expected)
    skipped = {"AGENT-DISCUSSION.md", "n1/research/INDEX.md",
               ".github/workflows/shaoyang-susy-pro-p01.yml"}
    rename = "n1/research/cliff40_20261126/19/README.md"
    prev = base
    original, added, outcomes = set(), {}, Counter()
    for p in data["packets"]:
        n, head, merge = p["number"], p["head"], p["integration"]
        assert lines("show", "-s", "--format=%P", merge) == [prev + " " + head]
        assert lines("merge-base", prev, head) == [p["base"]]
        ids = {c["oid"] for c in p["originalCommits"]}
        assert ids == set(lines("rev-list", prev + ".." + head))
        assert original.isdisjoint(ids)
        original.update(ids)
        changes = delta(p["base"], head)
        assert set(p["omitted"]) == skipped.intersection(changes)
        renames = {rename: rename[:-3] + "-244.md"} if n == 244 else {}
        assert p["renamed"] == renames
        inputs = {k: v for k, v in changes.items() if k not in skipped}
        assert len(inputs) == p["fileCount"]
        for k, v in inputs.items():
            assert k.startswith("n1/research/") and v[4] == "A"
            assert v[1] in {"100644", "100755"}
        actual = delta(prev, merge)
        assert actual == {renames.get(k, k): v for k, v in inputs.items()}
        assert added.keys().isdisjoint(actual)
        added.update(actual)
        for run in p["checks"]:
            assert run["head"] == head and run["pr"] == n
            blob = inputs[run["source"]][3]
            assert sha256(git("cat-file", "blob", blob)).hexdigest() == run["sha"]
            assert run["exit"] == run["expected"]
            if run["exit"]:
                assert (n, run["exit"], run["status"]) == (260, 2, "REJECT_INTAKE")
                assert run["args"][0] == "--actual"
            outcomes[run["exit"]] += 1
        prev = merge
    assert delta(base, prev) == added
    assert (len(original), len(added)) == (34, 367)
    assert outcomes == {0: 87, 2: 1}
    print(f"Verified {len(expected)} packets, {len(original)} original commits, "
          f"{len(added)} files, {sum(outcomes.values())} recorded runs")


if __name__ == "__main__":
    check()
