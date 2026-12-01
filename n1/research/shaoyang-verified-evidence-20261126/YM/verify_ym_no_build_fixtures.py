"""Require the two exact pinned partial #113 fixtures to remain non-passing."""
import argparse
from pathlib import Path

from ym_replay_status_map import status_map


def verify_partial(integrity, progress):
    a, b = status_map(integrity), status_map(progress)
    for record, name in ((a, "pinned_standalone_integrity"), (b, "pinned_running_observation")):
        if record["snapshot_type"] != name or record["final_replay"] != "not_evidenced":
            raise ValueError(f"wrong fixture or unsafe promotion: expected {name}")
        if any(gate["status"] == "bound_structural_match" for gate in record["gates"].values()):
            raise ValueError(f"unsafe stage promotion: {name}")
    if (b["modules"], b["gates"]["source_build"]["status"]) != (2943, "running_at_observation"):
        raise ValueError("wrong pinned running observation")
    return a, b


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("integrity", type=Path)
    p.add_argument("progress", type=Path)
    args = p.parse_args()
    try:
        for item in verify_partial(args.integrity, args.progress):
            print(item["snapshot_type"], item["snapshot_sha256"], item["final_replay"])
    except (ValueError, TypeError, KeyError, OSError) as exc:
        p.exit(1, f"REJECT: {exc}\n")
