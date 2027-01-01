"""Author's nonperturbative Q audit. A digest protects the claim, not its truth."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BASE = "747e247c45d690b88a3ad44f001cd91c44c95351"
WEIGHTS = dict(A1=4, A2=3, B1=8, B2=8, C1=7, C2=8, D1=9, D2=9,
               E1=7, E2=6, F1=10, F2=11, G=10)


def score():
    record = json.loads((ROOT / "np_evidence.json").read_text())
    if record["baseline"] != BASE or sum(WEIGHTS.values()) != 100:
        raise ValueError("wrong audit version")
    passed = set()
    for item in record["claims"]:
        key = item["gate"]
        if key not in WEIGHTS or key in passed or not item["result"].strip():
            raise ValueError(item)
        if not item["proofs"]:
            raise ValueError("missing proof")
        for filename, digest in item["proofs"].items():
            path = ROOT / filename
            if (path.resolve().parent != ROOT or path.suffix != ".md"
                    or path.name in ("README.md", "np_score.md")
                    or not path.read_bytes()
                    or hashlib.sha256(path.read_bytes()).hexdigest() != digest):
                raise ValueError(f"check {key} proof {filename} and reassess entry")
        if key == "G" and passed != set(WEIGHTS) - {"G"}:
            raise ValueError("final synthesis requires all other gates")
        passed.add(key)
        print(f'{key} +{WEIGHTS[key]}  {item["result"]}')
    print("Open", " ".join(k for k in WEIGHTS if k not in passed))
    return sum(WEIGHTS[k] for k in passed)


if __name__ == "__main__":
    print(f"SU(2) nonperturbative Q v1   {score()}/100   author assessment")
