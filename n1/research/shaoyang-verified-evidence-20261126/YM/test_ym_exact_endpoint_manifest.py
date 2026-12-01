"""Offline endpoint extraction regressions; no Lean invocation."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import ym_exact_endpoint_manifest as ex


class EndpointManifestTests(unittest.TestCase):
    def arrange(self, name):
        a, b, thm, _ = ex.ENDPOINTS[name]
        return {"challenge_module": a, "solution_module": b, "theorem_names": [thm],
                "permitted_axioms": sorted(ex.REQUIRED_AXIOMS)}

    def test_portable_pin_rejects_mutated_bytes(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root/"cfg").write_bytes(b"exact")
            pins = {"cfg": ex.git_blob(b"exact")}
            self.assertEqual(ex.pin_paths(root, pins)["cfg"]["git_blob"], pins["cfg"])
            (root/"cfg").write_bytes(b"exact\n")
            with self.assertRaisesRegex(ValueError, "Git blob mismatch"):
                ex.pin_paths(root, pins)

    def test_source_map_and_partial_receipt_do_not_pass(self):
        import json
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            def json_data(_root, relative):
                return json.dumps(self.arrange(Path(relative).stem)).encode()
            with patch.object(ex, "pin_paths", return_value={}), patch.object(ex, "read_relative", side_effect=json_data):
                source_only = ex.extract(root)
                self.assertEqual(source_only["state"], "not_passing")
                self.assertEqual(source_only["endpoints"]["ope"]["theorem"], "YMReview.OPE.constructed")
                with patch.object(ex, "status_map", return_value={"final_replay": "not_evidenced"}):
                    incomplete = ex.extract(root, root/"result.json")
                    self.assertEqual(incomplete["state"], "not_passing")
                    self.assertTrue(all(s["state"] == "not_evidenced" for s in incomplete["endpoints"].values()))

    def test_wrong_control_source_cannot_be_made_right_with_same_config(self):
        self.assertEqual(len(set(ex.CONTROLS_SOL.values())), 4)
        self.assertEqual(len(set(ex.CONTROLS_CHAL.values())), 2)
        self.assertIn(ex.CONTROL_CONFIG, {"db9406c5ef58916e5d3858166ef9c07a4ffc62db"})


if __name__ == "__main__":
    unittest.main()
