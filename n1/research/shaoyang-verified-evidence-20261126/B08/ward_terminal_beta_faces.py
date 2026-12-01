"""Exact structural check only; caller independently authenticates anchor and proofs."""
import hashlib
import json
import re
import sys
from fractions import Fraction as F
from pathlib import Path


def obj(v, keys):
    if type(v) is not dict or set(v) != set(keys.split()):
        raise ValueError("wrong object keys")
    return v


def rat(v):
    if type(v) is not str or not re.fullmatch(r"-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?", v):
        raise ValueError("exact integer/fraction string required")
    return F(v)


def interval(v):
    if type(v) is not list or len(v) != 2:
        raise ValueError("interval must have two endpoints")
    a, b = map(rat, v)
    if a > b:
        raise ValueError("reversed interval")
    return a, b


def sha(v, length=64):
    if type(v) is not str or not re.fullmatch(r"[0-9a-f]{%d}" % length, v):
        raise ValueError("invalid hash")


def row_digest(binding, target, orientation, side, beta, mass_segment, bound, proof):
    context = dict(binding, beta=list(map(str, interval(binding["beta"]))),
                   mass=list(map(str, interval(binding["mass"]))))
    payload = ["ward-terminal-beta-faces/2", context, list(map(str, target)),
               orientation, side, str(beta), list(map(str, mass_segment)), str(bound), proof]
    return hashlib.sha256(json.dumps(payload, sort_keys=True,
                                     separators=(",", ":")).encode("ascii")).hexdigest()


def verify(anchor, packet):
    a = obj(anchor, "binding target orientation authorized_row_sha256")
    b = obj(a["binding"], "source_commit history_sha256 extractor_sha256 admission_sha256 beta mass N t")
    sha(b["source_commit"], 40)
    for key in ("history_sha256", "extractor_sha256", "admission_sha256"):
        sha(b[key])
    if type(b["N"]) is not int or type(b["t"]) is not int or b["N"] != 42 or b["t"] != 14:
        raise ValueError("wrong original probe")
    beta, mass, target = interval(b["beta"]), interval(b["mass"]), interval(a["target"])
    if not 0 < beta[0] < beta[1] or mass != (F(-1,2592), F(0)):
        raise ValueError("wrong rectangle")
    if a["orientation"] not in ("increasing_faces", "decreasing_faces"):
        raise ValueError("invalid face orientation")
    if type(a["authorized_row_sha256"]) is not list:
        raise ValueError("authenticated row allowlist must be list")
    for proof in a["authorized_row_sha256"]:
        sha(proof)
    if len(set(a["authorized_row_sha256"])) != len(a["authorized_row_sha256"]):
        raise ValueError("duplicate row authorization")
    obj(packet, "version rows")
    if packet["version"] != "ward-terminal-beta-faces/2" or type(packet["rows"]) is not list:
        raise ValueError("schema version/rows")
    sides = {"left": [], "right": []}
    seen = set()
    authorized = set(a["authorized_row_sha256"])
    used = set()
    for row in packet["rows"]:
        obj(row, "binding side beta m bound proof_sha256")
        rb = obj(row["binding"], "source_commit history_sha256 extractor_sha256 admission_sha256 beta mass N t")
        if rb != b or type(rb["N"]) is not int or type(rb["t"]) is not int:
            raise ValueError("mismatched history or rectangle binding")
        side = row["side"]
        if side not in sides or rat(row["beta"]) != beta[int(side == "right")]:
            raise ValueError("mismatched face")
        part = interval(row["m"])
        if not mass[0] <= part[0] < part[1] <= mass[1] or (side,part) in seen:
            raise ValueError("duplicate or invalid face segment")
        seen.add((side,part))
        expected_below = (side == "left") == (a["orientation"] == "increasing_faces")
        value = rat(row["bound"])
        if not (value < target[0] if expected_below else value > target[1]):
            raise ValueError("strict face sign not established")
        sha(row["proof_sha256"])
        digest = row_digest(b, target, a["orientation"], side, rat(row["beta"]),
                            part, value, row["proof_sha256"])
        if digest not in authorized:
            raise ValueError("exact row and proof not admitted")
        used.add(digest)
        sides[side].append(part)
    for cells in sides.values():
        x = mass[0]
        for lo, hi in sorted(cells):
            if lo != x:
                raise ValueError("gap or overlapping face segments")
            x = hi
        if x != mass[1]:
            raise ValueError("uncovered face")
    if used != authorized:
        raise ValueError("unused row authorization")
    return {k: len(v) for k,v in sides.items()}


def no_duplicates(pairs):
    result = {}
    for k,v in pairs:
        if k in result:
            raise ValueError("duplicate JSON key")
        result[k] = v
    return result


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: ward_terminal_beta_faces.py ANCHOR.json PACKET.json")
    try:
        a, p = [json.loads(Path(x).read_text(), object_pairs_hook=no_duplicates) for x in sys.argv[1:]]
        print("STRUCTURE_ONLY", verify(a, p))
    except (OSError, ValueError, TypeError) as exc:
        sys.exit(f"REJECT: {exc}")
