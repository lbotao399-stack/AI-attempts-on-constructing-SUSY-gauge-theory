"""Check historical file integrity only. The author's score was withdrawn."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = "5144e83f245d0359161ae9d3c607e084c972946c"
DIGEST = "1321483ec90260eb858f0402ec90ad0a583cc1d51cea67a8cf31265c72234cc3"
NOTICE = (b"> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments "
          b"are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.\n\n")
MARKED = {"first-physical-lift.md", "fourth-weight-lift.md", "magnetic-transfer.md",
          "magnetic-floor.md", "common-domain.md", "common-product.md", "fixed-period.md",
          "physical-decoder.md", "physical-brackets.md", "pure-chiral.md"}


def verify_archive():
    record = json.loads((ROOT / "np_evidence.json").read_text())
    if (record["status"] != "archived" or record["claims"] != []
            or record["source_commit"] != SOURCE or record["audit"] != "AUDIT.md"
            or not (ROOT / "AUDIT.md").is_file()):
        raise ValueError("Inconsistent archive status")
    old = record["archived_record"]
    raw = (json.dumps(old, indent=2, ensure_ascii=False) + "\n").encode()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError("Changed historical manifest")
    checked = set()
    for claim in old["claims"]:
        for name, digest in claim["proofs"].items():
            data = (ROOT / name).read_bytes()
            if name in MARKED:
                if not data.startswith(NOTICE):
                    raise ValueError(f"Missing archive notice on {name}")
                data = data[len(NOTICE):]
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"Changed historical document body in {name}")
            checked.add(name)
    return len(checked)


if __name__ == "__main__":
    print(f"ARCHIVED. No active score. Verified {verify_archive()} historical document bodies. See AUDIT.md.")
