"""Score regressions. All theorem and acceptance fixtures live in a temporary test repository."""
import csv
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
VERIFY = runpy.run_path(str(HERE / "verify.py"))
score = VERIFY["score"]


class RubricTest(unittest.TestCase):
    def setUp(self):
        with (HERE / "rubric.tsv").open(encoding="utf-8") as stream:
            self.rows = list(csv.DictReader(stream, delimiter="\t"))
        self.data = {
            "version": VERIFY["VERSION"],
            "target": VERIFY["TARGET"],
            "reviews": {"steps": {"blob": "step-review", "file": "fixture.md"}},
            "evidence": {r["id"]: ["steps", "test." + r["id"]]
                         for r in self.rows if r["id"] not in {"H1", "U1"}},
            "completion": None,
        }
        self.checked = {v[1] for v in self.data["evidence"].values()}
        self.u1_typed = False

    def compose(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name).resolve()
        self.here = self.root / "n1" / "research" / "test"
        self.here.mkdir(parents=True)
        self.enterContext(patch.dict(score.__globals__, {"HERE": self.here, "BASE": self.root / "lean"}))
        self.git("init", "-q", str(self.root))
        source = self.here / "XuGap" / "Fixture.lean"
        source.parent.mkdir()
        source.write_text("-- data fixture only\n")
        target = self.here / "XuGap" / "ActualLatticeMassGapStatement.lean"
        target.write_text("-- target fixture, production replay checks the actual target\n")
        self.data["modules"] = {"XuGap.Fixture": self.git("hash-object", str(source)),
                                VERIFY["U1_TARGET_MODULE"]: self.git("hash-object", str(target))}
        self.git("add", ".")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "commit", "--no-gpg-sign", "-qm", "Local scoring fixture")
        revision = self.git("rev-parse", "HEAD")
        page = self.here / "composition.md"
        page.write_text(f"H1 input {revision}\nH1 ACCEPT test.H1\n")
        self.data["reviews"]["composition"] = {
            "file": page.name, "input": revision, "blob": self.git("hash-object", page.name),
        }
        self.data["evidence"]["H1"] = ["composition", "test.H1"]
        self.checked.add("test.H1")

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.here, text=True).strip()

    def dossier(self):
        self.compose()
        article = self.here / "fixture.md"
        article.write_text("".join(f"## {key}\n" for key in
                                   ("signature", "premise-1", "premise-2", *VERIFY["OBLIGATIONS"])))
        pin = self.git("hash-object", article.name)
        self.git("add", ".")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "commit", "--no-gpg-sign", "-qm", "Local scoring fixture")
        revision = self.git("rev-parse", "HEAD")
        self.data["completion"] = {
            "review": "application", "h1_theorem": "test.H1", "theorem": "test.U1",
            "target": VERIFY["U1_TARGET"],
            "signature": {"file": article.name, "blob": pin, "heading": "## signature"},
            "premises": {str(i): {"file": article.name, "blob": pin,
                                  "heading": f"## premise-{i}", "suppliers": ["test.A1"]}
                         for i in (1, 2)},
            "proofs": {k: {"file": article.name, "blob": pin, "heading": "## " + k,
                           "suppliers": ["test.H1"]}
                       for k in VERIFY["OBLIGATIONS"]},
        }
        self.checked.add("test.U1")
        self.u1_typed = True  # mock result; real compiler regression below
        lines = ["U1 decision ACCEPT", "U1 input " + revision,
                 "U1 H1 test.H1", "U1 theorem test.U1",
                 f"U1 target {VERIFY['U1_TARGET']} {self.data['modules'][VERIFY['U1_TARGET_MODULE']]}",
                 f"U1 signature {pin} ## signature"]
        lines.extend(f"U1 {k} {pin} ## {k}" for k in VERIFY["OBLIGATIONS"])
        lines.extend(f"U1 supplier {k} test.H1" for k in VERIFY["OBLIGATIONS"])
        lines.extend(f"U1 premise:{i} {pin} ## premise-{i}" for i in (1, 2))
        lines.extend(f"U1 supplier premise:{i} test.A1" for i in (1, 2))
        self.review = self.here / "application.md"
        self.review.write_text("\n".join(lines) + "\n")
        self.data["reviews"]["application"] = {
            "file": self.review.name, "blob": self.git("hash-object", self.review.name),
            "input": revision,
        }

    def result(self):
        return score(self.rows, self.data, self.checked, self.u1_typed)

    def test_conditional_ceiling(self):
        self.assertEqual(self.result(), 92)
        self.compose()
        self.assertEqual(self.result(), 92)
        page = VERIFY["report"](self.rows, self.data, self.result())
        self.assertIn("Unconditional mass gap open", page)
        self.assertIn("H1 checked", page)
        self.assertNotIn("100/100", page)

    def test_legacy_weights(self):
        self.rows.pop()
        self.rows[-1]["weight"] = "8"
        with self.assertRaisesRegex(ValueError, "terminal gates"):
            self.result()

    def test_cannot_insert_U1_as_a_lean_gate(self):
        self.data["evidence"]["U1"] = ["steps", "test.U1"]
        self.checked.add("test.U1")
        with self.assertRaisesRegex(ValueError, "unrecognized Lean gate"):
            self.result()

    def test_missing_predecessor(self):
        self.compose()
        self.data["evidence"].pop("G6")
        with self.assertRaisesRegex(ValueError, "missing predecessors"):
            self.result()

    def test_missing_composition(self):
        self.data["completion"] = {}
        with self.assertRaisesRegex(ValueError, "missing conditional composition"):
            self.result()

    def test_unaudited_composition(self):
        self.compose()
        self.checked.remove("test.H1")
        with self.assertRaisesRegex(ValueError, "unchecked"):
            self.result()

    def test_composition_reuses_review(self):
        self.compose()
        self.data["evidence"]["H1"][0] = "steps"
        with self.assertRaisesRegex(ValueError, "H1 scope review"):
            self.result()

    def test_duplicate_evidence_key(self):
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            json.loads('{"completion":null,"completion":{}}', object_pairs_hook=VERIFY["unique_keys"])

    def test_complete_fixture(self):
        self.dossier()
        self.assertEqual(self.result(), 100)
        self.assertIn("Unconditional mass gap accepted",
                      VERIFY["report"](self.rows, self.data, self.result()))

    def test_each_physical_obligation_is_required(self):
        self.dossier()
        proofs = self.data["completion"]["proofs"]
        for key in list(proofs):
            with self.subTest(key=key):
                item = proofs.pop(key)
                with self.assertRaisesRegex(ValueError, "incomplete U1 obligations"):
                    self.result()
                proofs[key] = item

    def test_different_theorem(self):
        self.dossier()
        self.data["completion"]["h1_theorem"] = "test.G6"
        with self.assertRaisesRegex(ValueError, "different H1 theorem"):
            self.result()

    def test_unconditional_theorem_must_be_checked(self):
        self.dossier()
        self.checked.remove("test.U1")
        with self.assertRaisesRegex(ValueError, "U1 theorem unchecked"):
            self.result()

    def test_unconditional_theorem_cannot_be_H1(self):
        self.dossier()
        self.data["completion"]["theorem"] = "test.H1"
        self.review.write_text(self.review.read_text().replace(
            "U1 theorem test.U1", "U1 theorem test.H1"))
        self.data["reviews"]["application"]["blob"] = self.git("hash-object", self.review.name)
        with self.assertRaisesRegex(ValueError, "distinct unconditional theorem"):
            self.result()

    def test_unconditional_theorem_cannot_be_an_existing_gate(self):
        self.dossier()
        self.data["completion"]["theorem"] = "test.G6"
        self.review.write_text(self.review.read_text().replace(
            "U1 theorem test.U1", "U1 theorem test.G6"))
        self.data["reviews"]["application"]["blob"] = self.git("hash-object", self.review.name)
        with self.assertRaisesRegex(ValueError, "U1 theorem already credited"):
            self.result()

    def test_signature_and_premise_inventory_are_required(self):
        self.dossier()
        for key in ("signature", "premises"):
            with self.subTest(key=key):
                item = self.data["completion"].pop(key)
                with self.assertRaisesRegex(ValueError, "missing U1 dossier"):
                    self.result()
                self.data["completion"][key] = item

    def test_signature_and_premise_inventory_are_distinct(self):
        self.dossier()
        self.data["completion"]["premises"]["1"]["heading"] = "## signature"
        with self.assertRaisesRegex(ValueError, "repeated proof location premise:1"):
            self.result()

    def test_distinct_checked_theorem_without_typed_target(self):
        self.dossier()
        self.u1_typed = False
        with self.assertRaisesRegex(ValueError, "U1 theorem target not checked"):
            self.result()

    def test_missing_or_unchecked_obligation_supplier(self):
        self.dossier()
        item = self.data["completion"]["proofs"]["construction"]
        for suppliers in ([], ["test.not_checked"], ["test.U1"]):
            with self.subTest(suppliers=suppliers):
                item["suppliers"] = suppliers
                with self.assertRaisesRegex(ValueError, "construction unchecked or missing suppliers"):
                    self.result()

    def test_missing_or_unchecked_premise_supplier(self):
        self.dossier()
        item = self.data["completion"]["premises"]["1"]
        for suppliers in ([], ["test.not_checked"]):
            with self.subTest(suppliers=suppliers):
                item["suppliers"] = suppliers
                with self.assertRaisesRegex(ValueError, "premise:1 unchecked or missing suppliers"):
                    self.result()

    def test_omitted_premise_row(self):
        self.dossier()
        self.data["completion"]["premises"].pop("1")
        with self.assertRaisesRegex(ValueError, "inconsistent U1 review"):
            self.result()

    def test_wrong_target_name(self):
        self.dossier()
        self.data["completion"]["target"] = "test.H1"
        with self.assertRaisesRegex(ValueError, "U1 target mismatch"):
            self.result()

    def test_actual_lean_typecheck_rejects_conditional_alias(self):
        self.dossier()
        # This toy target tests the checker only, not any physical theorem.
        # A distinct declaration alias with the H1 conditional type must fail.
        # Both Lean invocations run in the temporary repo, outside the
        # pinned project. Elan may have no default toolchain there.
        (self.here / "lean-toolchain").write_bytes((HERE / "lean-toolchain").read_bytes())
        overlay = self.root / "overlay"
        namespace = overlay / "XuGap"
        namespace.mkdir(parents=True)
        target = namespace / "ActualLatticeMassGapStatement.lean"
        target.write_text("namespace XuGap\ndef ActualLatticeMassGapStatement : Prop := True\nend XuGap\n")
        source = namespace / "Fixture.lean"
        source.write_text("import XuGap.ActualLatticeMassGapStatement\nnamespace test\n"
                          "theorem H1 : False → True := fun _ => True.intro\n"
                          "theorem U1_alias : False → True := H1\n"
                          "theorem U1 : XuGap.ActualLatticeMassGapStatement := True.intro\n"
                          "end test\n")
        env = dict(os.environ, LEAN_PATH=str(overlay))
        for path in (target, source):
            subprocess.run(["lean", "-j1", "--trust=0", "-R", str(overlay),
                            "-o", str(path.with_suffix(".olean")), str(path)],
                           cwd=self.here, env=env, check=True, capture_output=True, text=True)
        check = VERIFY["check_unconditional_type"]
        owners = {"test.U1": "XuGap.Fixture", "test.U1_alias": "XuGap.Fixture"}
        self.assertTrue(check(self.data, owners, env))
        self.data["completion"]["theorem"] = "test.U1_alias"
        with self.assertRaisesRegex(RuntimeError, "type mismatch"):
            check(self.data, owners, env)

    def test_unconditional_theorem_missing_from_dossier(self):
        self.dossier()
        self.data["completion"].pop("theorem")
        with self.assertRaisesRegex(ValueError, "missing U1 dossier"):
            self.result()

    def test_application_reuses_review(self):
        self.dossier()
        self.data["completion"]["review"] = "composition"
        with self.assertRaisesRegex(ValueError, "separate review"):
            self.result()

    def test_inconsistent_decisions(self):
        self.dossier()
        self.review.write_text(self.review.read_text() + "U1 decision HOLD\n")
        self.data["reviews"]["application"]["blob"] = self.git("hash-object", self.review.name)
        with self.assertRaisesRegex(ValueError, "inconsistent U1 review"):
            self.result()

    def test_scope_mismatch(self):
        self.dossier()
        self.data["completion"]["proofs"]["chiral"]["heading"] = "## limits"
        with self.assertRaisesRegex(ValueError, "repeated proof location chiral"):
            self.result()

    def test_edited_source_pin(self):
        self.dossier()
        self.data["modules"]["XuGap.Fixture"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "H1 source"):
            self.result()

    def test_edited_proof(self):
        self.dossier()
        (self.here / "fixture.md").write_text("## unrelated\n")
        with self.assertRaisesRegex(ValueError, "changed evidence"):
            self.result()

    def test_conflicting_composition(self):
        self.dossier()
        page = self.here / "composition.md"
        page.write_text(page.read_text() + "H1 HOLD test.H1\n")
        self.data["reviews"]["composition"]["blob"] = self.git("hash-object", page.name)
        with self.assertRaisesRegex(ValueError, "inconsistent H1 review"):
            self.result()

    def test_extra_application_records(self):
        self.dossier()
        base = self.review.read_text()
        for line in ["U1 input other", "U1 theorem other", "U1 chiral wrong",
                     "U1 decision ACCEPT", " u1 decision hold", "U1 HOLD"]:
            with self.subTest(line=line):
                self.review.write_text(base + line + "\n")
                self.data["reviews"]["application"]["blob"] = self.git("hash-object", self.review.name)
                with self.assertRaisesRegex(ValueError, "inconsistent U1 review"):
                    self.result()

    def test_application_input_changed_the_lean_suite(self):
        self.dossier()
        src = self.here / "XuGap" / "Fixture.lean"
        src.write_text("-- different fixture\n")
        self.git("add", ".")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "commit", "--no-gpg-sign", "-qm", "Different source fixture")
        self.data["reviews"]["application"]["input"] = self.git("rev-parse", "HEAD")
        with self.assertRaisesRegex(ValueError, "U1 source"):
            self.result()

    def test_stale_composition_input(self):
        self.dossier()
        self.data["reviews"]["composition"]["input"] = self.git("rev-parse", "HEAD")
        with self.assertRaisesRegex(ValueError, "inconsistent H1 review"):
            self.result()


if __name__ == "__main__":
    unittest.main()
