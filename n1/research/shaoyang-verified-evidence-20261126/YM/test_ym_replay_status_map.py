"""Synthetic hash-inventory regressions; not a run of the physical project."""
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest

import test_ym_replay_receipt as base_tests
from ym_replay_status_map import DEPENDENCIES, INPUTS, SUBMISSION_MANIFEST, status_map


class StatusMapTests(unittest.TestCase):
    def make_bundle(self, root):
        base_tests.ReplayReceiptTests().write_run(root)
        path = root / "result.json"
        data = json.loads(path.read_text())
        data["input_manifest_hashes"] = INPUTS
        for gate in ("integrity_before", "integrity_after"):
            data[gate]["submission_manifest_sha256"] = SUBMISSION_MANIFEST
        data["dependencies"] = {"lean": "Lean (version 4.32.0, x86_64-unknown-linux-gnu, commit synthetic, Release)",
                                "packages": [{"name": n, "revision": revision, "tracked_changes": False}
                                             for n, revision in DEPENDENCIES.items()]}
        for tool in ("comparator", "lean4export"):
            name = "build-" + tool
            log = name + ".log"
            (root / log).write_text("synthetic receipt")
            data["commands"].append({
                "name": name, "log": log, "command": ["lake", "build", tool],
                "exit_code": 0, "expected_behavior": True, "finished_utc": data["finished_utc"],
            })
        path.write_text(json.dumps(data))
        return path, {p.name: sha256(p.read_bytes()).hexdigest() for p in root.iterdir()}

    def test_unbound_candidate_has_no_final_credit(self):
        with tempfile.TemporaryDirectory() as d:
            path, _ = self.make_bundle(Path(d))
            self.assertEqual(status_map(path)["final_replay"], "not_evidenced")

    def test_bound_coverage_and_mutation(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            path, inventory = self.make_bundle(root)
            self.assertEqual(status_map(path, inventory)["final_replay"], "bound_structural_match_only")
            with (root / "comparator-ope.log").open("a") as f:
                f.write("tampered but diagnostic still there")
            with self.assertRaisesRegex(ValueError, "wrong independent digest: comparator-ope.log"):
                status_map(path, inventory)

    def test_rehashed_wrong_source_and_toolchain_cannot_pass(self):
        for scenario, pattern in (("source", "wrong source SOURCES"), ("toolchain", "wrong original submission Lean"),
                                  ("dependency", "unbound pinned submission dependencies")):
            with self.subTest(scenario=scenario), tempfile.TemporaryDirectory() as d:
                path, inventory = self.make_bundle(Path(d))
                data = json.loads(path.read_text())
                if scenario == "source":
                    for key in ("integrity_before", "integrity_after"):
                        data[key]["submission_manifest_sha256"] = "0" * 64
                elif scenario == "toolchain":
                    data["dependencies"]["lean"] = "Lean (version 4.34.0, fake Release)"
                else:
                    data["dependencies"]["packages"][0]["revision"] = "0" * 40
                path.write_text(json.dumps(data))
                inventory["result.json"] = sha256(path.read_bytes()).hexdigest()
                with self.assertRaisesRegex(ValueError, pattern):
                    status_map(path, inventory)

    def test_wrong_result_binding(self):
        with tempfile.TemporaryDirectory() as d:
            path, inventory = self.make_bundle(Path(d))
            inventory["result.json"] = "0" * 64
            with self.assertRaisesRegex(ValueError, "independently supplied inventory result"):
                status_map(path, inventory)


if __name__ == "__main__":
    unittest.main()
