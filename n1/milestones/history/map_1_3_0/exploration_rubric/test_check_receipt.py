import json
from pathlib import Path
import unittest

from check_receipt import assess, no_duplicates

def record(**updates):
    r = json.loads(Path(__file__).with_name("example.json").read_text())
    r.update(updates)
    return r

class TestReceipt(unittest.TestCase):
    def test_agreement(self):
        r = assess(record())
        self.assertEqual(r["delta_exploratory"], "1/2")
        self.assertEqual(r["official_delta"], "0")
    def test_unrelated_or_duplicate(self):
        self.assertEqual(assess(record(new_evidence=False))["tier"], "E1")
    def test_disagreement_no_upgrade(self):
        r = assess(record(author_tier="E3", review_tier="E2", resolved=False))
        self.assertEqual((r["tier"], r["delta_exploratory"]), ("E1","0"))
    def test_indeterminate_disagreement_preserves_prior(self):
        self.assertEqual(assess(record(prior_tier="E2", author_tier="E2", review_tier="E0", resolved=False))["tier"], "E2")
    def test_reject_huge_precision(self):
        with self.assertRaises(ValueError):
            assess(record(weight="1e-999999999"))
    def test_confirmed_demotion(self):
        self.assertEqual(assess(record(prior_tier="E2", author_tier="E1", review_tier="E1"))["delta_exploratory"], "-1/2")
    def test_reject_false_resolution(self):
        with self.assertRaises(ValueError):
            assess(record(review_tier="E1"))
    def test_reject_self_review(self):
        with self.assertRaises(ValueError):
            assess(record(reviewer=" Example AUTHOR "))
    def test_reject_unpinned_vote(self):
        with self.assertRaises(ValueError):
            assess(record(source_digest="main"))
    def test_canonical_gate(self):
        with self.assertRaises(ValueError):
            assess(record(author_tier="E4", review_tier="E4"))
        with self.assertRaises(ValueError):
            assess(record(author_tier="E4", review_tier="E4", canonical_accepted=True))
        self.assertEqual(assess(record(author_tier="E4", review_tier="E4", canonical_accepted=True,
                            canonical_digest="a"*40))["official_delta"], "0")
    def test_reject_duplicate_json(self):
        with self.assertRaises(ValueError):
            json.loads('{"tier":1,"tier":2}', object_pairs_hook=no_duplicates)
    def test_exact_fractional_weight(self):
        self.assertEqual(assess(record(weight="0.3"))["delta_exploratory"], "3/40")

if __name__ == "__main__":
    unittest.main()
