"""Stage the three original challenges and the reconstructed solutions for Comparator."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil


HERE = Path(__file__).resolve().parent


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_exercises(exercises):
    # The solution receives only the exercise modules transitively imported by its root.
    replay = json.loads((exercises / "result.json").read_text())["exercises"]
    pending = ["OctoberEndpoints"]
    checked = {}
    while pending:
        name = pending.pop()
        if name in checked:
            continue
        path = HERE.parent / (name + ".lean")
        row = replay[name]
        obj = exercises / (name + ".olean")
        log = exercises / (name + ".log")
        if (row["exit"] != 0 or sha(path) != row["source_sha256"] or sha(log) != row["log_sha256"]
                or sha(obj) != row["object_sha256"]):
            raise ValueError(f"Exercise provenance mismatch for {name}")
        checked[name] = row["object_sha256"]
        for dep in re.findall(r"^import\s+([\w.]+)", path.read_text(), re.M):
            if (HERE.parent / (dep + ".lean")).is_file():
                pending.append(dep)
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path, help="Pinned committee package containing submission/ and verification/")
    parser.add_argument("review", type=Path, help="Freshly compiled committee object directory")
    parser.add_argument("exercises", type=Path, help="Replay directory with a checked OctoberEndpoints.olean")
    parser.add_argument("project", type=Path, help="New directory for the isolated Lake project")
    parser.add_argument("--packed", action="store_true",
                        help="Use a standalone OctoberRecoveredProofs.olean from the exercise directory")
    args = parser.parse_args()
    package, review, exercises, project = (p.resolve() for p in
        (args.package, args.review, args.exercises, args.project))
    source = package / "submission"
    verification = package / "verification"
    roots = {"Challenge": source, "AcceptanceChallenge": verification, "OPEChallenge": verification,
             "OctoberReconstructedChallenges": HERE, "OctoberReconstructedSolutions": HERE}
    excluded = set(roots) | {"Solution", "CombinedAcceptance", "OPECheck", "ConcreteSU2"}
    configs = [json.loads((verification / (name + ".json")).read_text())
               for name in ("submission", "acceptance", "ope")]
    joined = json.loads((HERE / "recovered.json").read_text())
    if (joined["theorem_names"] != [cfg["theorem_names"][0] for cfg in configs] or
            any(cfg["permitted_axioms"] != joined["permitted_axioms"] for cfg in configs)):
        raise ValueError("The three original target names or axiom policies differ.")

    if args.packed:
        packed = exercises / "OctoberRecoveredProofs.olean"
        checked = {"OctoberRecoveredProofs": sha(packed)}
    else:
        checked = check_exercises(exercises)

    project.mkdir(parents=True, exist_ok=False)
    lib = project / ".lake/build/lib/lean"
    lib.mkdir(parents=True)
    shutil.copyfile(source / "lean-toolchain", project / "lean-toolchain")
    shutil.copyfile(HERE / "recovered.json", project / "recovered.json")
    for name, parent in roots.items():
        shutil.copyfile(parent / (name + ".lean"), project / (name + ".lean"))
    if args.packed:
        (project / "OctoberReconstructedSolutions.lean").write_text(
            "-- SPDX-License-Identifier: Apache-2.0\nimport OctoberRecoveredProofs\n")
    (project / "lakefile.toml").write_text(
        'name = "october_reconstructed"\nversion = "0.1.0"\n[leanOptions]\n'
        'maxHeartbeats = 0\nmaxRecDepth = 4096\n[[lean_lib]]\nname = "OctoberReconstruction"\n'
        'roots = ' + json.dumps(list(roots)) + '\n')
    for name in checked:
        (lib / (name + ".olean")).symlink_to(exercises / (name + ".olean"))
    for folder in [source / ".lake/build/lib/lean", review,
                   *sorted((source / ".lake/packages").glob("*/.lake/build/lib/lean"))]:
        for path in folder.iterdir():
            if path.name.startswith(".") or path.name.split(".")[0] in excluded:
                continue
            target = lib / path.name
            if target.is_symlink() and target.resolve() == path.resolve():
                continue
            target.symlink_to(path.resolve(), target_is_directory=path.is_dir())
    record = {"roots": {name: sha(project / (name + ".lean")) for name in roots},
              "config_sha256": sha(project / "recovered.json"), "exercise_objects": checked,
              "excluded_solution_modules": sorted(excluded - set(roots))}
    (project / "stage.json").write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    main()
