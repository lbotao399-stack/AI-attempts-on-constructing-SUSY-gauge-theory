"""No source/receipt case can imply deployment or live execution."""
from pathlib import Path
import unittest
from unittest.mock import patch
import ym_execution_projection as projection

P = Path("/ignored")


class ExecutionProjectionTests(unittest.TestCase):
    def test_stored_package_does_not_imply_deployment(self):
        with patch.object(projection, "extract", return_value={"endpoints": {"submission": {}, "ope": {}}}):
            result = projection.project(package=P)
        self.assertEqual(result["stored_source"]["state"], "pinned_endpoint_bytes_matched")
        self.assertEqual(result["deployed_source"]["state"], "not_evidenced")
        self.assertEqual(result["execution"]["state"], "not_evidenced")

    def test_dated_progress_is_not_live(self):
        fixture = dict(snapshot_type="pinned_running_observation", snapshot_sha256="fixture",
                       observed_at="2026-11-25T17:16:45.242333+00:00", modules=2943, final_replay="not_evidenced")
        with patch.object(projection, "status_map", return_value=fixture):
            result = projection.project(receipt=P)
        self.assertEqual(result["execution"]["state"], "historical_running_observation")
        self.assertEqual(result["execution"]["live"], "not_observed")
        self.assertEqual(result["deployed_source"]["state"], "not_evidenced")

    def test_archived_bound_receipt_with_endpoint_bytes_is_not_live(self):
        fixture = dict(snapshot_type="final_candidate", snapshot_sha256="fixture",
                       final_replay="bound_structural_match_only")
        with patch.object(projection, "status_map", return_value=fixture), patch.object(
                projection, "extract", side_effect=[{"endpoints": {"submission": {}}},
                                                   {"state": "bound_structural_match_only"}]):
            result = projection.project(package=P, receipt=P, inventory={})
        self.assertEqual(result["execution"]["endpoint_transcript_identity"], "matched")
        self.assertEqual(result["execution"]["live"], "not_observed")
        self.assertEqual(result["deployed_source"]["state"], "not_evidenced")


if __name__ == "__main__":
    unittest.main()
