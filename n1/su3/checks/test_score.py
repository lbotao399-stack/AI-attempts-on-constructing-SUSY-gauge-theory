import importlib.util
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

spec = importlib.util.spec_from_file_location("score", Path(__file__).resolve().parents[1] / "score.py")
score = importlib.util.module_from_spec(spec)
spec.loader.exec_module(score)


class TestScore(unittest.TestCase):
    def test_map(self):
        weights, _ = score.catalog()
        self.assertEqual((len(weights), sum(weights.values())), (103, 100))
        self.assertEqual(score.evaluate(weights, {}, {}), (set(), set(), {}))

    def test_parent_display_and_common_witness(self):
        import contextlib
        from io import StringIO
        _, scope = score.catalog()
        out = StringIO()
        with contextlib.redirect_stdout(out):
            score.show_gate(scope, "C14")
            score.show_gate(scope, "B08.3.4")
        self.assertIn("Subgates C14.1 C14.2", out.getvalue())
        self.assertIn(scope["B08.3.4"][1]["common_witness_rule"], out.getvalue())
        with self.assertRaises(ValueError):
            score.show_gate(scope, "C99")

    def test_duplicates(self):
        with self.assertRaises(ValueError):
            score.unique([("A01", 1), ("A01", 1)])

    def setUp(self):
        self.weights = {"A01": 1, "A02": 1, "F10": 1}
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        old = score.ROOT
        self.addCleanup(setattr, score, "ROOT", old)
        self.root = Path(self.tmp.name)
        for folder in ("proofs", "reviews"):
            (self.root / folder).mkdir()
        self.paper = self.root / "proofs" / "fixture.md"
        self.paper.write_text("synthetic test")
        self.sub = {k: dict(author="Fixture A", section="1", requires=deps,
                            files={self.paper.name: score.digest(self.paper)})
                    for k, deps in [("A01", []), ("A02", ["A01"])]}

    def evaluate(self, reviews=None):
        score.ROOT = self.root
        return score.evaluate(self.weights, self.sub, reviews or {})

    def review(self, k, verdict="accept"):
        pin = self.evaluate()[2][k]
        review = self.root / "reviews" / (k + ".md")
        review.write_text(f"Fixture B {verdict} {k} {pin}")
        return dict(verdict=verdict, reviewer="Fixture B", type="AI", file=review.name,
                    sha256=score.digest(review), receipt=pin)

    def test_proposal_and_reopen(self):
        self.assertEqual(self.evaluate()[:2], (set(), set(self.sub)))
        reviews = {"A02": self.review("A02")}
        self.assertEqual(self.evaluate(reviews)[0], set())
        reviews["A01"] = self.review("A01")
        self.assertEqual(self.evaluate(reviews)[0], set(self.sub))
        reviews["A01"] = self.review("A01", "reopen")
        self.assertEqual(self.evaluate(reviews)[:2], (set(), set()))

    def test_stale_proof(self):
        self.paper.write_text("replacement")
        with self.assertRaises(ValueError):
            self.evaluate()

    def test_stale_review(self):
        reviews = {"A02": self.review("A02")}
        self.sub["A01"]["section"] = "2"
        with self.assertRaises(ValueError):
            self.evaluate(reviews)

    def test_self_review(self):
        with self.assertRaises(ValueError):
            self.evaluate({"A01": dict(self.review("A01"), reviewer="fixture a")})

    def test_cycle(self):
        self.sub["A01"]["requires"] = ["A02"]
        with self.assertRaises(ValueError):
            self.evaluate()

    def test_final_join(self):
        self.sub["F10"] = self.sub["A02"]
        with self.assertRaises(ValueError):
            self.evaluate()

    def test_unknown(self):
        self.sub["H1"] = self.sub["A01"]
        with self.assertRaises(ValueError):
            self.evaluate()


if __name__ == "__main__":
    unittest.main()
