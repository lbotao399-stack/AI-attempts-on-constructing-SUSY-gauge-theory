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
            suite = make_snapshot(ROOT, snap, plan, require_git=args.require_git)
            run_suite(snap, suite, args.jobs)
        return 0
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        print("Historical replay failed:", exc, file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
