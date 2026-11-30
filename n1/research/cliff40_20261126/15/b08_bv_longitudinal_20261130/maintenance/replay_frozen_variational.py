#!/usr/bin/env python3
"""Check inherited science at HEAD, then replay the immutable af8a1738 gate.

The old packet freezes a generated repository index and its old workflow.
Those maintenance snapshots belong to af8a1738. Every scientific byte is
checked against the current checkout before the unchanged historical gate
runs in an exact detached worktree. No historical manifest is rewritten.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

REPOSITORY = Path(__file__).resolve().parents[6]
FROZEN_COMMIT = "af8a1738822ea8644907c49dd702af12c2b6bfbd"
FROZEN_TREE = "79076ace0d981f7d9a7781f6158e2f14146f4d9a"
PACKET = "n1/research/cliff40_20261126/15/b08_bv_variational_20261130"
GENERATOR = "docs/maintenance/research_index.py"


def git(*arguments, cwd=REPOSITORY):
    return subprocess.run(["git", *arguments], cwd=cwd, check=True,
                          capture_output=True).stdout


def frozen_bytes(path):
    return git("show", FROZEN_COMMIT + ":" + path)


def main():
    assert git("rev-parse", FROZEN_COMMIT + "^{tree}").decode().strip() == FROZEN_TREE
    manifest = json.loads(frozen_bytes(PACKET + "/verification_manifest.json"))
    provenance = json.loads(frozen_bytes(PACKET + "/input_provenance.json"))
    paths = {PACKET + "/" + row["path"] for row in manifest["files"]}
    paths.add(PACKET + "/verification_manifest.json")
    paths.add(GENERATOR)
    paths.update(row["repository_path"] for row in provenance["source_copies"])
    paths.update(row["repository_path"] for row in provenance["inherited_repository_inputs"])
    paths.update(row["path"] for row in provenance["protected_original_files"])
    for path in sorted(paths):
        assert (REPOSITORY / path).read_bytes() == frozen_bytes(path), path
    actual_packet_paths = {
        path.relative_to(REPOSITORY).as_posix()
        for path in (REPOSITORY / PACKET).rglob("*")
        if path.is_file() and "__pycache__" not in path.parts and path.suffix != ".pyc"
    }
    assert actual_packet_paths == {PACKET + "/" + row["path"] for row in manifest["files"]} | {
        PACKET + "/verification_manifest.json"}
    current_head = git("rev-parse", "HEAD").decode().strip()
    current_tree = git("rev-parse", "HEAD^{tree}").decode().strip()
    with tempfile.TemporaryDirectory(prefix="b08-frozen-variational-") as temporary:
        worktree = Path(temporary) / "checkout"
        git("worktree", "add", "--detach", str(worktree), FROZEN_COMMIT)
        try:
            assert git("rev-parse", "HEAD", cwd=worktree).decode().strip() == FROZEN_COMMIT
            assert git("rev-parse", "HEAD^{tree}", cwd=worktree).decode().strip() == FROZEN_TREE
            result = subprocess.run([
                sys.executable, "-I", "-B", str(worktree / PACKET / "verify_packet.py"),
                "--replay"], cwd=worktree, capture_output=True, text=True, check=True)
            record = json.loads(result.stdout)
            assert record["passed"] is True
            assert record["primary_scientific_method_groups"] == 2
            assert record["new_completion_credit"] == 0
            assert record["physical_tuning_certified"] is False
            git("diff", "--exit-code", cwd=worktree)
        finally:
            git("worktree", "remove", str(worktree))
    git("diff", "--exit-code")
    print(json.dumps({
        "passed": True,
        "current_head": current_head,
        "current_tree": current_tree,
        "current_scientific_files_equal_frozen_input": len(paths),
        "frozen_replay_commit": FROZEN_COMMIT,
        "frozen_replay_tree": FROZEN_TREE,
        "historical_gate_stdout_sha256": hashlib.sha256(result.stdout.encode()).hexdigest(),
        "historical_gate": record,
        "maintenance_snapshots_reinterpreted_as_current": False,
        "scientific_manifest_changed": False,
        "new_completion_credit": 0,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
