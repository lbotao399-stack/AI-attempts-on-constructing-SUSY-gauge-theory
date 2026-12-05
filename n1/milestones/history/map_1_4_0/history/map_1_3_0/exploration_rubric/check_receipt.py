"""Validate and compare an advisory exploration receipt without changing the canonical ledger."""
import json
import re
import sys
from decimal import Decimal, InvalidOperation
from fractions import Fraction

TIERS = {"E0": 0, "E1": 1, "E2": 2, "E3": 3, "E4": 4}
HASH = re.compile(r"(?:[0-9a-f]{40}|[0-9a-f]{64})\Z")
MILESTONE = re.compile(r"[A-F][0-9]{2}\Z")

def no_duplicates(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError("duplicate JSON key: " + k)
        out[k] = v
    return out

def assess(record):
    if not isinstance(record, dict):
        raise ValueError("receipt must be an object")
    if record.get("version") != "1.0" or record.get("route") != "wilson_majorana":
        raise ValueError("invalid rubric version or route")
    for name, fmt in (("milestone", MILESTONE), ("source_digest", HASH)):
        if not isinstance(record.get(name), str) or not fmt.fullmatch(record[name]):
            raise ValueError("invalid " + name)
    try:
        if not isinstance(record.get("weight"), str) or not re.fullmatch(r"[0-9]{1,3}(?:\.[0-9]{1,8})?", record["weight"]):
            raise ValueError("weight must be a decimal string")
        w = Decimal(record["weight"])
        if not w.is_finite() or not 0 < w <= 100:
            raise ValueError("weight out of range")
        weight = Fraction(w)
    except (InvalidOperation, ArithmeticError):
        raise ValueError("invalid weight") from None
    actor, reviewer = record.get("author"), record.get("reviewer")
    if not all(isinstance(x, str) and x.strip() for x in (actor, reviewer)):
        raise ValueError("missing author or reviewer")
    if actor.strip().casefold() == reviewer.strip().casefold():
        raise ValueError("reviewer must be separately attributed")
    values = [record.get(k) for k in ("prior_tier", "author_tier", "review_tier")]
    if any(not isinstance(x, str) or x not in TIERS for x in values):
        raise ValueError("unknown tier")
    for k in ("canonical_accepted", "new_evidence", "resolved"):
        if type(record.get(k)) is not bool:
            raise ValueError(k + " must be boolean")
    prior, proposed, reviewed = [TIERS[x] for x in values]
    if 4 in [prior, proposed, reviewed]:
        if not record["canonical_accepted"]:
            raise ValueError("E4 requires existing canonical acceptance")
        if not isinstance(record.get("canonical_digest"), str) or not HASH.fullmatch(record["canonical_digest"]):
            raise ValueError("E4 requires a pinned canonical reference")
    if record["canonical_accepted"] and prior == 4:
        current, status = prior, "canonical-already-accepted"
    elif not record["new_evidence"]:
        current, status = prior, "unchanged"
    else:
        for k in ("scope", "evidence", "remaining"):
            if not isinstance(record.get(k), str) or not record[k].strip():
                raise ValueError("new evidence requires " + k)
        if record["resolved"] and proposed != reviewed:
            raise ValueError("resolved submissions must agree")
        if proposed != reviewed:
            current, status = prior, "disagreement-no-upgrade"
        else:
            current, status = reviewed, "review-agreed"
    return {"status": status, "tier": f"E{current}",
            "delta_exploratory": str(weight * (current-prior) / 4),
            "official_delta": "0", "mode": "advisory-only"}

def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_receipt.py RECEIPT.json")
    try:
        with open(sys.argv[1], encoding="utf-8") as f:
            record = json.load(f, object_pairs_hook=no_duplicates)
        print(json.dumps(assess(record), sort_keys=True))
    except (OSError, ValueError) as exc:
        raise SystemExit(str(exc)) from None

if __name__ == "__main__":
    main()
