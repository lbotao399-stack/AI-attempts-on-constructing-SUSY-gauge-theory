"""Offline negative tests against endpoint splices."""
import unittest
from ym_exact_endpoint_manifest import ENDPOINTS, REQUIRED_AXIOMS
from ym_endpoint_log_identity import KERNEL, PASS, parse_endpoint_log


def log(name, with_audit=False, audit="propext"):
    left, right, thm, _ = ENDPOINTS[name]
    return (f"Exporting #[Quot, {thm}, propext] from {left}\n"
            + (f"info: Source.lean:1:0: '{thm}' depends on axioms: [{audit}]\n" if with_audit else "")
            + f"Exporting #[Quot, {thm}, propext] from {right}\n{KERNEL}\n{PASS}\n")


def check(name, text):
    left, right, thm, _ = ENDPOINTS[name]
    return parse_endpoint_log(text, left, right, thm, allowed_axioms=REQUIRED_AXIOMS,
                              other_theorems=[entry[2] for k, entry in ENDPOINTS.items() if k != name])


class EndpointLogTests(unittest.TestCase):
    def test_each_endpoint_without_invented_axiom_report(self):
        for n in ENDPOINTS:
            self.assertIsNone(check(n, log(n))["endpoint_axiom_report"])

    def test_whole_log_splice_rejected(self):
        for expected in ENDPOINTS:
            for supplied in set(ENDPOINTS) - {expected}:
                with self.assertRaisesRegex(ValueError, "challenge/solution"):
                    check(expected, log(supplied))

    def test_relabelled_module_with_wrong_theorem_rejected(self):
        original = log("ope")
        foreign = original.replace("YMReview.OPE.constructed", "YangMills.jointExistence")
        with self.assertRaisesRegex(ValueError, "wrong theorem"):
            check("ope", foreign)

    def test_axiom_reports_independent_of_export_list(self):
        self.assertEqual(check("ope", log("ope", True))["endpoint_axiom_report"], ["propext"])
        with self.assertRaisesRegex(ValueError, "unexpected endpoint axiom"):
            check("ope", log("ope", True, "sorryAx"))

    def test_marker_must_follow_exports(self):
        t = log("submission").splitlines()
        with self.assertRaisesRegex(ValueError, "misordered terminal"):
            check("submission", "\n".join(t[-2:] + t[:2]))


if __name__ == "__main__":
    unittest.main()
