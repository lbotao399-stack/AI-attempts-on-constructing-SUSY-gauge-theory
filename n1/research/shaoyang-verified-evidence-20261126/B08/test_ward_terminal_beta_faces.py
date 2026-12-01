import copy
import json
import unittest
from ward_terminal_beta_faces import verify, no_duplicates, row_digest, interval, rat


class TestFaces(unittest.TestCase):
    def setUp(self):
        self.b = dict(source_commit="a"*40, history_sha256="b"*64,
                      extractor_sha256="c"*64, admission_sha256="d"*64,
                      beta=["10", "20"], mass=["-1/2592", "0"], N=42,t=14)
        self.a = dict(binding=self.b, target=["3","4"], orientation="increasing_faces",
                      authorized_row_sha256=[])
        def row(side, beta, m, bound):
            return dict(binding=self.b, side=side, beta=beta, m=m, bound=bound,
                        proof_sha256="e"*64)
        self.p = dict(version="ward-terminal-beta-faces/2", rows=[
            row("left","10",["-1/2592","-1/5184"],"2"),
            row("left","10",["-1/5184","0"],"5/2"),
            row("right","20",["-1/2592","0"],"5")])

        self.mint_synthetic_anchor()

    def mint_synthetic_anchor(self, rows=None):
        # Fixture only: in production an independent verifier issues this anchor.
        if rows is None:
            rows = self.p["rows"]
        self.a["authorized_row_sha256"] = [
            row_digest(self.b, interval(self.a["target"]), self.a["orientation"],
                       row["side"], rat(row["beta"]), interval(row["m"]),
                       rat(row["bound"]), row["proof_sha256"]) for row in rows]

    def reject(self, change, mint=False):
        p = copy.deepcopy(self.p)
        change(p["rows"])
        if mint:
            self.mint_synthetic_anchor(p["rows"])
        with self.assertRaises(ValueError):
            verify(self.a,p)

    def test_tiled(self):
        self.assertEqual(verify(self.a,self.p), {"left":2,"right":1})

    def test_reversed_orientation(self):
        self.a["orientation"] = "decreasing_faces"
        self.p["rows"][0]["bound"] = "5"
        self.p["rows"][1]["bound"] = "6"
        self.p["rows"][2]["bound"] = "2"
        self.mint_synthetic_anchor()
        self.assertEqual(verify(self.a,self.p), {"left":2,"right":1})

    def test_duplicate(self):
        self.reject(lambda rows: rows.append(rows[0]))
        self.reject(lambda rows: rows.append(dict(rows[0],m=["-2/5184","-1/5184"])))
        with self.assertRaises(ValueError):
            json.loads('{"a":1,"a":2}', object_pairs_hook=no_duplicates)

    def test_binding(self):
        for key in ("history_sha256","extractor_sha256","admission_sha256","source_commit"):
            self.reject(lambda rows: rows[0].update(binding=dict(self.b,**{key:"f"*len(self.b[key])})))
        self.reject(lambda rows: rows[0].update(beta="20"))

    def test_gap_and_overlap(self):
        self.reject(lambda rows: rows.pop(0), mint=True)
        self.reject(lambda rows: rows[1].update(m=["-1/10368","0"]), mint=True)
        self.reject(lambda rows: rows[1].update(m=["-1/2592","0"]), mint=True)

    def test_same_proof_cannot_authorize_changed_value_or_geometry(self):
        self.reject(lambda rows: rows[0].update(bound="-900"))
        def shift(rows):
            rows[0]["m"][1] = "-1/7776"
            rows[1]["m"][0] = "-1/7776"
        self.reject(shift)

    def test_same_row_cannot_authorize_changed_signed_context(self):
        self.a["target"] = ["7/2","9/2"]
        with self.assertRaisesRegex(ValueError, "exact row and proof not admitted"):
            verify(self.a,self.p)

    def test_rounded_or_non_strict(self):
        self.reject(lambda rows: rows[0].update(bound="3"))
        self.reject(lambda rows: rows[0].update(bound=2.99))
        self.reject(lambda rows: rows[1].update(proof_sha256="f"*64))


if __name__ == '__main__':
    unittest.main()
