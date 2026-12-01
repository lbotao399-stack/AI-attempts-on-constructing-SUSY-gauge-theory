"""Build a standalone three-root proof object from a checked October kernel replay."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from stage import sha

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path, help="Built October submission")
    parser.add_argument("review", type=Path, help="Committee object directory")
    parser.add_argument("exercises", type=Path, help="Completed public --joint-37, --joint-39, --joint-40, --joint-41, --joint-43, --joint-44, --joint-45, --joint-46, --joint-50, --joint-51, --joint-55, --joint-65, --joint-67, --joint-69, --joint-72, --joint-74, --joint-77 --joint-79 or --joint-83 replay")
    parser.add_argument("output", type=Path, help="New directory for the standalone object")
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    exercise = args.exercises.resolve()
    packet = HERE.parent
    suite = json.loads((exercise / "result.json").read_text())
    supported = {"joint-37": 37, "joint-39": 39, "joint-40": 40, "joint-41": 41, "joint-43": 43, "joint-44": 44, "joint-45": 45, "joint-46": 46, "joint-50": 50, "joint-51": 51, "joint-55": 55, "joint-65": 65, "joint-67": 67, "joint-69": 69, "joint-72": 72, "joint-74": 74, "joint-77": 77, "joint-79": 79, "joint-83": 83}
    number = supported.get(suite.get("suite"))
    if number is None or suite["status"] != "passed":
        raise ValueError("Expected a completed joint-37, joint-39, joint-40, joint-41, joint-43, joint-44, joint-45, joint-46, joint-50, joint-51, joint-55, joint-65, joint-67, joint-69, joint-72, joint-74, joint-77 joint-79 or joint-83 kernel replay")
    module = f"OctoberJoint{number}Replay"
    verdict = exercise / (module + ".log")
    reference = json.loads((packet / f"october_joint{number}_replay.json").read_text())
    if (verdict.read_bytes() != (packet / f"october_joint{number}_verdict.txt").read_bytes()
            or suite["exercises"][module]["kernel_replay"] != reference["kernel"]):
        raise ValueError(f"Kernel transcript differs from the recorded {number}-body replay")
    for name, row in suite["exercises"].items():
        if sha(exercise / (name + ".olean")) != row["object_sha256"] or sha(packet / (name + ".lean")) != row["source_sha256"]:
            raise ValueError(f"Exercise input mismatch for {name}")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    source = args.submission.resolve()
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    def lake(*command):
        return subprocess.check_output([args.lake, "env", *command], cwd=source, env=env, text=True).strip()
    lean = lake("which", "lean")
    if lake("lean", "--version") != suite["lean"]:
        raise ValueError("Proof-pack compiler differs from the exercise compiler")
    base_path = lake("printenv", "LEAN_PATH")
    env.update(LEAN_PATH=os.pathsep.join([str(exercise), str(args.review.resolve()), base_path]),
               LEAN_NUM_THREADS="1", OCTOBER_PACK_SUITE=str(number), OCTOBER_KERNEL_VERDICT=str(verdict),
               OCTOBER_PACKED_OBJECT=str(out / "OctoberRecoveredProofs.olean"))
    log = out / "OctoberPackProofs.log"
    with log.open("w") as stream:
        subprocess.run([lean, "-j1", "-M12000", "-DmaxRecDepth=4096", "-DmaxHeartbeats=0",
                        HERE / "OctoberPackProofs.lean"], cwd=source, env=env, check=True,
                       stdout=stream, stderr=subprocess.STDOUT)
    transcript = log.read_text()
    if "PACKED_PUBLIC_ROOTS roots=3 " not in transcript:
        raise ValueError("Missing standalone proof graph")
    print(transcript, end="")
    print("Standalone object SHA-256", sha(out / "OctoberRecoveredProofs.olean"))


if __name__ == "__main__":
    main()
