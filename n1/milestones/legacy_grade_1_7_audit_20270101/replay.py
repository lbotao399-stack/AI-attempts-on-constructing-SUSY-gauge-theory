#!/usr/bin/env python3
"""Replay the legacy correction in a fresh temporary workspace on exact public bytes."""
import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = "abebcc715226b5c15809d87f9096b1b6dbf4d533"
INPUTS = (
    "n1/milestones/manage.py", "coordination/manage.py",
    "n1/milestones/ledger.json", "n1/milestones/assessment.json",
    "n1/milestones/history/map_1_6_0/ledger.json",
    "n1/milestones/history/map_1_7_0/ledger.json",
    "n1/milestones/history/map_1_7_0/assessment.json",
    "n1/milestones/history/map_1_39_0/ledger.json",
    "n1/milestones/history/map_1_39_0/assessment.json",
    "n1/milestones/grade_transition.py",
    "n1/milestones/grade_transitions/map_1_40_0.json",
    "coordination/project.json", "coordination/assessment.json",
    "coordination/tasks.json", "coordination/grade_transition.py",
    "COORDINATION.md",
)
OUTPUT_SHA256 = {
    "n1/milestones/manage.py": "d725aa85649730e76f65a04faa3607d8818fa4133bac4db6898dcba84e837f6c",
    "coordination/manage.py": "17a74346da8d44167c29a2c1b6d6f1ef07afe8b8f2e034f0d2c0db917660299d",
}


def main():
    repo = Path(sys.argv[1] if len(sys.argv)>1 else ".").resolve()
    with tempfile.TemporaryDirectory(prefix="historical-grade-review-") as tmp:
        root = Path(tmp)
        for item in INPUTS:
            path = root/item
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(subprocess.check_output(
                ["git", "-C", str(repo), "show", BASE+":"+item]))
        subprocess.run(["patch","-p1","--batch","--forward","-i",str(HERE/"compatibility.patch")],
                       cwd=root,check=True)
        for item, expected in OUTPUT_SHA256.items():
            assert hashlib.sha256((root/item).read_bytes()).hexdigest()==expected,item
        test = root/"n1/milestones/test_grade_review_family_legacy.py"
        test.write_bytes((HERE/"test_grade_review_family_legacy.py").read_bytes())
        subprocess.run([sys.executable,"-I","-B",str(test)],cwd=root,check=True)
        print("Exact patched programs and legacy/current-view regression passed; live checkout unchanged.")


if __name__ == "__main__":
    main()
