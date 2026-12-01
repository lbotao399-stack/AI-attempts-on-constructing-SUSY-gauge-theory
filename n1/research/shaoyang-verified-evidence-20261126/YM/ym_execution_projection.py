"""Separate stored sources, deployed readback, and dated execution evidence.

This program projects existing local evidence. It never queries a live process,
does not infer deployment from checkout presence and never records live_running.
"""
import argparse
import json
from pathlib import Path

from ym_exact_endpoint_manifest import COMMIT, extract
from ym_replay_status_map import status_map


def project(*, package=None, receipt=None, inventory=None):
    out = {
        "schema": "ym-execution-projection/v1",
        "committee_commit": COMMIT,
        "stored_source": {"state": "not_checked"},
        "deployed_source": {"state": "not_evidenced", "requires": "independent readback from actual owner run host"},
        "execution": {"state": "not_evidenced", "live": "not_observed"},
        "result_evidence": "not_evidenced",
    }
    if package is not None:
        static = extract(package)  # omit runtime input on purpose
        out["stored_source"] = {"state": "pinned_endpoint_bytes_matched", "endpoint_names": sorted(static["endpoints"])}
    if receipt is not None:
        observed = status_map(receipt, inventory)
        out["result_evidence"] = observed["final_replay"]
        r = out["execution"]
        r["receipt_sha256"] = observed["snapshot_sha256"]
        if observed["snapshot_type"] == "pinned_running_observation":
            r.update(state="historical_running_observation", observed_at=observed["observed_at"],
                     completed_project_modules=observed["modules"])
        elif observed["snapshot_type"] == "pinned_standalone_integrity":
            r.update(state="standalone_integrity_only")
        elif observed["final_replay"] == "bound_structural_match_only":
            # Status map can match log hashes, but cannot verify that runtime
            # deployed/ran the stored images. Mark this boundary explicitly.
            r.update(state="archived_receipt_structure_matched")
            if package is not None:
                endpoint = extract(package, receipt, inventory)
                out["result_evidence"] = endpoint["state"]
                r["endpoint_transcript_identity"] = "matched"
    return out


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--package", type=Path)
    p.add_argument("--receipt", type=Path)
    p.add_argument("--owner-inventory", type=Path)
    a = p.parse_args()
    try:
        result = project(package=a.package, receipt=a.receipt,
                         inventory=json.loads(a.owner_inventory.read_text()) if a.owner_inventory else None)
    except (ValueError, OSError, KeyError, TypeError) as e:
        p.exit(1, f"REJECT: {e}\n")
    print(json.dumps(result, indent=2))
