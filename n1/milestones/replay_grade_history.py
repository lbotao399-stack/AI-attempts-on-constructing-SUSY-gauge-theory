"""Replay the preceding published assessment with its exact historical programs.

Current graders may change their dispatchers and test fixtures. The predecessor
must nevertheless pass its *own* unmodified publication guard and workflow.
This runner does not edit the checkout or execute arbitrary YAML commands.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
VERSION = re.compile(r"[0-9]+\.[0-9]+\.[0-9]+\Z")
SHA = re.compile(r"[0-9a-f]{40}\Z")

# Literally the commands reviewed in the 1.13 workflow. Preserve their order in
# the report; independent subprocesses share only the read-only historical inputs.
HISTORICAL_113 = [
    ("coordination/manage.py", "check"),
    ("coordination/test_manage.py",),
    ("n1/milestones/manage.py", "check"),
    ("n1/milestones/test_current_supplier_scoring.py",),
    ("n1/milestones/test_overlap_route_scoring.py",),
    ("n1/milestones/test_graded_scoring.py",),
    ("n1/milestones/test_spectral_sources.py",),
    ("n1/milestones/test_overlap_spin.py",),
    ("n1/milestones/test_overlap_partial_grade.py",),
    ("coordination/test_fractional_assessment.py",),
    ("coordination/test_priority_fractional_integration.py",),
]

# The live successor workflow is deliberately small. On a later transition this
# exact suite is replayed on the preceding snapshot, including its older replay.
SUCCESSOR_SUITE = [
    ("n1/milestones/replay_grade_history.py", "--require-git", "--jobs", "2"),
    ("n1/milestones/manage.py", "check"),
    ("coordination/manage.py", "check"),
    ("n1/milestones/test_grade_transition.py",),
]

DOCUMENTS = {
    "README.md", "assessment.json", "catalog.md", "ledger.json",
    "obstructions.md", "revisions.md", "scope_audit.md", "workflow.md",
}
TOP_DOCS = {
    "COORDINATION.md": "COORDINATION.md",
    "coordination/project.json": "project.json",
    "coordination/assessment.json": "coordination_assessment.json",
}


def require(ok: bool, message: str):
    if not ok:
        raise ValueError(message)


def version_tuple(value: str) -> tuple[int, ...]:
    require(isinstance(value, str) and VERSION.fullmatch(value),
            "invalid version")
    return tuple(map(int, value.split(".")))


def git_blob(raw: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def safe_relative(path: str) -> Path:
    require(isinstance(path, str) and path and "\\" not in path
            and all(part not in ("", ".", "..") for part in path.split("/")),
            "unsafe archive path")
    return Path(path)


def archive_file(archive: Path, path: str) -> Path:
    rel = safe_relative(path)
    if rel.parent == Path("n1/milestones") and rel.name in DOCUMENTS:
        return archive / rel.name
    if path in TOP_DOCS:
        return archive / TOP_DOCS[path]
    return archive / "programs" / rel


def git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(root), *args],
                                   stderr=subprocess.STDOUT)


def has_git_commit(root: Path, commit: str) -> bool:
    return (root / ".git").exists() and subprocess.run(
        ["git", "-C", str(root), "cat-file", "-e", commit + "^{commit}"],
        capture_output=True).returncode == 0


def verified_archive(root: Path, plan: dict) -> tuple[Path, dict[str, Path]]:
    pred = plan["predecessor"]
    version_tuple(pred)
    require(version_tuple(plan["version"]) > version_tuple(pred),
            "invalid transition order")
    archive = root / "n1/milestones/history" / ("map_" + pred.replace(".", "_"))
    require(isinstance(plan["archive"], dict) and bool(plan["archive"]),
            "missing archive manifest")
    frozen = {}
    for path, expected in plan["archive"].items():
        require(isinstance(expected, str) and SHA.fullmatch(expected),
                "invalid archive blob: " + str(path))
        rawfile = archive_file(archive, path)
        require(rawfile.is_file() and not rawfile.is_symlink(),
                "missing regular archive file: " + path)
        require(git_blob(rawfile.read_bytes()) == expected,
                "archive byte mismatch: " + path)
        frozen[path] = rawfile

    # A minimal historical fixture cannot omit the documents or original
    # programs that validate the published map and all its old test inputs.
    required = {
        *("n1/milestones/" + name for name in DOCUMENTS),
        *TOP_DOCS, ".github/workflows/coordination.yml",
        "n1/milestones/manage.py", "n1/milestones/published_pin.py",
        "coordination/manage.py",
    }
    if pred == "1.13.0":
        required |= {
            "n1/milestones/partial_grade_published_pin.py",
            "n1/milestones/overlap_partial_grade_1_13.py",
            "n1/milestones/test_overlap_spin.py",
            "n1/milestones/test_graded_scoring.py",
            "n1/milestones/test_overlap_partial_grade.py",
        }
    else:
        required |= {
            "n1/milestones/grade_transition.py",
            "n1/milestones/grade_transition_pin.py",
            "n1/milestones/replay_grade_history.py",
            "n1/milestones/test_grade_transition.py",
            "coordination/grade_transition.py",
        }
    require(required <= frozen.keys(),
            "required historical inputs omitted: " + ", ".join(sorted(required - frozen.keys())))
    old = json.loads(frozen["n1/milestones/ledger.json"].read_bytes())
    require(old["map_version"] == pred, "archive is not the immediate predecessor")
    return archive, frozen


def archived_suite(frozen: dict[str, Path], predecessor: str):
    # Parse only this reviewed workflow's literal simple Python invocations.
    # Never execute arbitrary shell, interpolation or any other YAML command.
    raw = frozen[".github/workflows/coordination.yml"].read_text()
    lines = [line.strip()[len("run: "):] for line in raw.splitlines()
             if line.strip().startswith("run: ")]
    require(all(line.startswith("python3 -I -B ") for line in lines),
            "unsupported historical workflow command")
    suite = [tuple(line.split()[3:]) for line in lines]
    expected = HISTORICAL_113 if predecessor == "1.13.0" else SUCCESSOR_SUITE
    require(suite == expected, "historical workflow commands differ from reviewed suite")
    return expected


def link_external_tree(source: Path, target: Path):
    """The historical programs read other unchanged proof directories.

    Use read-through symlinks, never hard links to mutable files. Their exact
    evidence bytes are checked by the unmodified historical validators.
    """
    for item in source.iterdir():
        if item.name in (".git", ".github", "n1", "coordination",
                         "COORDINATION.md"):
            continue
        dst = target / item.name
        if not dst.exists() and not dst.is_symlink():
            dst.symlink_to(item, target_is_directory=item.is_dir())
    for item in (source / "n1").iterdir():
        if item.name != "milestones":
            dst = target / "n1" / item.name
            if not dst.exists() and not dst.is_symlink():
                dst.symlink_to(item, target_is_directory=item.is_dir())


def extract_historical(root: Path, snap: Path, plan: dict):
    """Use the actual pinned pre-transition commit for all small input trees."""
    commit = plan["source_main"]["commit"]
    expected_tree = plan["source_main"]["tree"]
    require(git(root, "rev-parse", commit + "^{tree}").decode().strip() == expected_tree,
            "actual source-main tree differs from plan")
    paths = ("n1/milestones", "coordination", ".github", "COORDINATION.md")
    with subprocess.Popen(
        ["git", "-C", str(root), "archive", "--format=tar", commit, "--", *paths],
        stdout=subprocess.PIPE,
    ) as proc:
        try:
            with tarfile.open(fileobj=proc.stdout, mode="r|") as bundle:
                bundle.extractall(path=snap, filter="data")
        finally:
            proc.stdout.close()
        require(proc.wait() == 0, "could not materialize historical Git tree")


def attach_git_objects(root: Path, snap: Path, commit: str):
    """Create only a temporary Git ref namespace; original objects read-only."""
    common_dir = Path(git(root, "rev-parse", "--path-format=absolute",
                          "--git-common-dir").decode().strip())
    objects = common_dir / "objects"
    require(objects.is_dir() and "\n" not in str(objects) and os.pathsep not in str(objects),
            "invalid Git object store")
    # Every unchanged historical runner also creates a temporary object store
    # whose alternates point to its immediate parent. Beyond Git's alternate
    # nesting limit, an exact original commit becomes invisible despite being
    # present in the checkout. Inherit a direct read-only anchor to the outer
    # actual object store across recursive subprocesses; never replace an
    # already inherited anchor. This affects object lookup only, not the
    # historical ref, commit/tree/blob pins, suite, or archive-byte comparison.
    inherited = os.environ.get("GIT_ALTERNATE_OBJECT_DIRECTORIES", "")
    direct = str(objects)
    if direct not in inherited.split(os.pathsep):
        os.environ["GIT_ALTERNATE_OBJECT_DIRECTORIES"] = (
            inherited + os.pathsep + direct if inherited else direct)
    subprocess.run(["git", "init", "-q", "--object-format=sha1", str(snap)], check=True)
    # Do not also link the immediate parent in this new runner. A direct
    # anchor alone preserves lookup but old Git helpers combine stderr with
    # stdout; a too-deep on-disk chain would still emit warnings and spoil
    # exact rev-parse comparisons. Reset the chain here, while leaving the
    # old archived runners and their on-disk alternate behavior intact.
    # HEAD is intentionally the exact historical source main, not the current
    # candidate/merge commit. Some old tests export packet ancestry from HEAD.
    (snap / ".git/HEAD").write_text(commit + "\n")
    git(snap, "update-ref", "refs/remotes/origin/main", commit)
    require(git(snap, "rev-parse", "HEAD").decode().strip() == commit,
            "historical Git context does not resolve to source main")
    git(snap, "cat-file", "-e", commit + "^{commit}")


def fixture_without_git(root: Path, snap: Path, predecessor: str):
    """A local partial fixture is useful, but is never acceptable for CI."""
    shutil.copytree(root / "n1/milestones", snap / "n1/milestones")
    shutil.copytree(root / "coordination", snap / "coordination")
    shutil.copytree(root / ".github", snap / ".github")
    shutil.copy2(root / "COORDINATION.md", snap / "COORDINATION.md")
    pred = version_tuple(predecessor)
    # Older tests intentionally enumerate all known history directories. Do not
    # let the new predecessor archive or later archival additions enter them.
    history = snap / "n1/milestones/history"
    for directory in history.iterdir():
        match = re.fullmatch(r"map_(\d+)_(\d+)_(\d+)", directory.name)
        if match and tuple(map(int, match.groups())) >= pred:
            shutil.rmtree(directory)
    newer = snap / "n1/milestones/grade_transitions"
    if pred == (1, 13, 0) and newer.exists():
        shutil.rmtree(newer)


def make_snapshot(root: Path, snap: Path, plan: dict, *, require_git: bool):
    _, frozen = verified_archive(root, plan)
    historical_suite = archived_suite(frozen, plan["predecessor"])
    commit = plan["source_main"]["commit"]
    require(isinstance(commit, str) and SHA.fullmatch(commit), "invalid historical main")
    git_exists = has_git_commit(root, commit)
    require(not require_git or git_exists, "historical Git objects are mandatory in CI")
    if git_exists:
        extract_historical(root, snap, plan)
        attach_git_objects(root, snap, commit)
    else:
        print("WARNING: local partial fixture lacks historical Git objects; "
              "Git-dependent legacy tests may skip. Not acceptable for CI.", flush=True)
        fixture_without_git(root, snap, plan["predecessor"])
    for path, source in frozen.items():
        dst = snap / safe_relative(path)
        raw = source.read_bytes()
        if git_exists:
            require(dst.is_file() and dst.read_bytes() == raw,
                    "archive differs from actual historical tree: " + path)
        # Only overwrite new independent local copies, not symlinks or external files.
        require(not dst.is_symlink(), "historical destination is symlink: " + path)
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(raw)
    link_external_tree(root, snap)
    return historical_suite


def run_suite(snap: Path, suite, jobs: int):
    def execute(command):
        return subprocess.run([sys.executable, "-I", "-B", *command],
                              cwd=snap, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True)
    # Keep original checks and each regression independent. A failed check does
    # not hide failures in any other command. All return codes are mandatory.
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(execute, suite))
    failures = []
    for command, result in zip(suite, results):
        print("=== historical: python3 -I -B " + " ".join(command) + " ===")
        print(result.stdout, end="" if result.stdout.endswith("\n") else "\n")
        print("historical exit:", result.returncode, flush=True)
        if result.returncode:
            failures.append(command)
    require(not failures, "failed historical commands: " +
            "; ".join(" ".join(command) for command in failures))
    print(f"All {len(suite)} unmodified historical workflow commands passed")



RECURSIVE_EDGE = SUCCESSOR_SUITE[0]
RUNNER_REL = "n1/milestones/replay_grade_history.py"
# These exact archived drivers have been inspected: main performs only plan
# selection/validation, a temporary directory, make_snapshot and run_suite.
# A later incompatible driver requires an explicit fresh compatibility review.
LEGACY_REPLAY_RUNNER_BLOBS = {
    "c716f57aa31a75bce6b953c3ddc04da282edca84",
    "16bc14e29d3723c4fdcdce63f9203fe7c5cee3cf",
}


def split_historical_suite(suite, predecessor):
    """Turn only the known recursive edge into a traversal; never drop leaves."""
    suite = [tuple(cmd) for cmd in suite]
    if predecessor == "1.13.0":
        require(suite == HISTORICAL_113, "unexpected terminal historical suite")
        return False, suite
    require(suite == SUCCESSOR_SUITE, "unexpected successor historical suite")
    return True, suite[1:]


def local_plan(root, expected_version):
    version_tuple(expected_version)
    ledger = json.loads((root / "n1/milestones/ledger.json").read_bytes())
    require(ledger["map_version"] == expected_version, "historical ledger version mismatch")
    path = root / "n1/milestones/grade_transitions" / ("map_" + expected_version.replace(".", "_") + ".json")
    require(path.is_file() and not path.is_symlink(), "missing regular historical plan")
    plan = json.loads(path.read_bytes())
    require(plan["version"] == expected_version, "historical plan version mismatch")
    return plan


def historical_driver(child, parent_plan):
    """Load the unchanged archived runner after both frozen and Git pin checks."""
    expected = parent_plan["archive"][RUNNER_REL]
    require(expected in LEGACY_REPLAY_RUNNER_BLOBS or expected == git_blob(Path(__file__).read_bytes()),
            "historical runner API has not been reviewed for iterative equivalence")
    path = child / RUNNER_REL
    require(path.is_file() and not path.is_symlink(), "missing historical runner")
    require(git_blob(path.read_bytes()) == expected, "historical runner archive hash mismatch")
    require(git(child, "rev-parse", "HEAD:" + RUNNER_REL).decode().strip() == expected,
            "historical runner Git hash mismatch")
    result = runpy.run_path(str(path), run_name="_authenticated_historical_runner")
    require(callable(result.get("make_snapshot")) and callable(result.get("run_suite")),
            "historical runner API unavailable")
    return result


def external_link_inventory(root):
    """Capture outer paths once: later untracked additions are not historical inputs."""
    result = {}
    for directory, excluded in ((Path("."), {".git", ".github", "n1", "coordination", "COORDINATION.md"}),
                                (Path("n1"), {"milestones"})):
        for item in (root / directory).iterdir():
            if item.name not in excluded:
                result[directory / item.name] = item.resolve(strict=True)
    return result


def direct_external_links(outer, child, inventory=None):
    """Flatten only existing read-through links created by historical runner."""
    inventory = external_link_inventory(outer) if inventory is None else inventory
    for rel, desired in inventory.items():
        item, dest = outer / rel, child / rel
        require(dest.is_symlink(), "missing historical external read-through link: " + str(dest))
        require(item.resolve(strict=True) == desired and dest.resolve(strict=True) == desired,
                "external read-through target changed: " + str(dest))
        dest.unlink()
        dest.symlink_to(item, target_is_directory=item.is_dir())
    # No extra links or links to deleted ephemeral parent paths may survive.
    child_inventory = external_link_inventory(child)
    require(child_inventory == inventory, "unexpected external link inventory")
    for rel in inventory:
        require((child / rel).is_symlink(), "external read-through path is not a symlink")


def direct_git_context(child, plan, outer_objects, anchor):
    """Preserve exact refs and all actual Git objects with bounded alternate depth."""
    commit = plan["source_main"]["commit"]
    tree = plan["source_main"]["tree"]
    os.environ["GIT_ALTERNATE_OBJECT_DIRECTORIES"] = anchor
    alternates = child / ".git/objects/info/alternates"
    require(not alternates.is_symlink(), "temporary Git alternate file is symlink")
    alternates.parent.mkdir(parents=True, exist_ok=True)
    alternates.write_text(str(outer_objects) + "\n")
    require(git(child, "rev-parse", "HEAD").decode().strip() == commit,
            "historical HEAD changed")
    require(git(child, "rev-parse", "refs/remotes/origin/main").decode().strip() == commit,
            "historical main ref changed")
    require(git(child, "rev-parse", "HEAD^{tree}").decode().strip() == tree,
            "historical tree changed")
    for rel, blob in plan["archive"].items():
        path = child / safe_relative(rel)
        require(path.is_file() and not path.is_symlink() and git_blob(path.read_bytes()) == blob,
                "historical frozen input changed after rebasing: " + rel)
        require(git(child, "rev-parse", "HEAD:" + rel).decode().strip() == blob,
                "historical Git input changed after rebasing: " + rel)


def iterative_replay(root, first_plan, folder, jobs, first_driver=None):
    """Replay every exact historical leaf plus all recursive-edge validations.

    Authenticate each original driver and invoke its own snapshot builder and
    leaf runner. The recursive return value is discharged only after all of its
    descendant checks pass. Keep at most two stage trees and one leaf fixture.
    The outer repository and all archived regular files are untouched.
    """
    parent = root
    plan = first_plan
    driver = first_driver or {"make_snapshot": make_snapshot, "run_suite": run_suite}
    objects = Path(git(root, "rev-parse", "--path-format=absolute", "--git-common-dir").decode().strip()) / "objects"
    require(objects.is_dir() and "\n" not in str(objects) and os.pathsep not in str(objects),
            "invalid outer object store")
    original = os.environ.get("GIT_ALTERNATE_OBJECT_DIRECTORIES")
    entries = (original or "").split(os.pathsep) if original else []
    anchor = os.pathsep.join(dict.fromkeys([*entries, str(objects)]))
    seen = set()
    receipts = []
    failed_leaves = []
    inventory = external_link_inventory(root)
    try:
        while True:
            current, predecessor = plan["version"], plan["predecessor"]
            require(current not in seen, "repeated historical transition")
            require(version_tuple(predecessor) < version_tuple(current), "invalid historical order")
            seen.add(current)
            child = folder / ("stage-" + predecessor)
            child.mkdir()
            os.environ["GIT_ALTERNATE_OBJECT_DIRECTORIES"] = anchor
            suite = driver["make_snapshot"](parent, child, plan, require_git=True)
            recurse, leaves = split_historical_suite(suite, predecessor)
            direct_external_links(root, child, inventory)
            direct_git_context(child, plan, objects, anchor)
            if parent != root:
                shutil.rmtree(parent)
                # Re-check after its former objects/symlink path no longer exists.
                direct_git_context(child, plan, objects, anchor)
            print(f"=== authenticated historical edge {current} -> {predecessor} ===", flush=True)
            try:
                driver["run_suite"](child, leaves, jobs)
            except (OSError, ValueError, subprocess.CalledProcessError) as exc:
                # The original recursive suite reports all independent checks,
                # even on failure. Continue ONLY after structural pins pass.
                failed_leaves.append((current, predecessor, str(exc)))
                print(f"Historical leaf failure {current} -> {predecessor}: {exc}", flush=True)
            direct_external_links(root, child, inventory)
            direct_git_context(child, plan, objects, anchor)
            receipts.append((current, predecessor, recurse, len(leaves)))
            if not recurse:
                shutil.rmtree(child)
                break
            driver = historical_driver(child, plan)
            plan = local_plan(child, predecessor)
            parent = child
        # Every recursive edge's return code is the conjunction of its exact
        # snapshot validation, leaf returns and the successful descendant.
        if failed_leaves:
            raise ValueError("Failed historical leaf suites: " + "; ".join(
                f"{current} -> {pred}: {exc}" for current, pred, exc in failed_leaves))
        for current, predecessor, recurse, count in reversed(receipts):
            print(f"Historical edge {current} -> {predecessor}: {count} leaf commands passed; "
                  + ("exact descendant replay passed" if recurse else "terminal suite passed"), flush=True)
        return receipts
    finally:
        if original is None:
            os.environ.pop("GIT_ALTERNATE_OBJECT_DIRECTORIES", None)
        else:
            os.environ["GIT_ALTERNATE_OBJECT_DIRECTORIES"] = original

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--version", help="transition version (default live ledger)")
    parser.add_argument("--require-git", action="store_true", help="mandatory in CI")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    try:
        version = args.version or json.loads((HERE / "ledger.json").read_bytes())["map_version"]
        version_tuple(version)
        require(1 <= args.jobs <= 8, "jobs must be between 1 and 8")
        path = HERE / "grade_transitions" / ("map_" + version.replace(".", "_") + ".json")
        plan = json.loads(path.read_bytes())
        require(version == plan["version"], "transition descriptor version mismatch")
        with tempfile.TemporaryDirectory(prefix="grade-history-") as folder:
            snap = Path(folder)
            if args.require_git:
                iterative_replay(ROOT, plan, snap, args.jobs)
            else:
                suite = make_snapshot(ROOT, snap, plan, require_git=False)
                run_suite(snap, suite, args.jobs)
        return 0
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        print("Historical replay failed:", exc, file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
