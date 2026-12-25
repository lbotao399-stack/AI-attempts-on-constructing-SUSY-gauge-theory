"""Independent budget, proof, publication and substitution checks for the spectral decisions."""
import copy
from fractions import Fraction
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BEFORE = HERE / "history/map_1_10_0"
INITIAL = HERE / "history/map_1_11_0_initial"
MEANS = HERE / "history/map_1_11_0_means"
STEP = HERE / "history/map_1_11_0_step"
TRAJECTORY = HERE / "history/map_1_11_0_trajectory"
INDUCTION = HERE / "history/map_1_11_0_induction"
WITNESS = HERE / "history/map_1_11_0_witness"
MASS = HERE / "history/map_1_11_0_mass"
helpers = runpy.run_path(str(HERE / "test_ordered_ward.py"))
read, nodes, atoms, index = (helpers[k] for k in ("read", "nodes", "atoms", "index"))
manager, coord, pins = (helpers[k] for k in ("manager", "coord", "pins"))
ACTIVE, NATIVE, GRADES = (helpers[k] for k in ("ACTIVE", "NATIVE", "GRADES"))
UNITS = {"C14": 2, "D01": 2, "D04": 1, "D06": 1, "D07": 1, "D10": 2}
WINNERS = {(route, mid + ".1"): Fraction(units, 5)
           for route in ACTIVE for mid, units in UNITS.items() if mid != "C14" or route == ACTIVE[0]}


class SpectralSources(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old = read(BEFORE / "ledger.json")
        cls.before = read(BEFORE / "assessment.json")
        cls.neutral = manager.spectral_sources_ledger(False)
        cls.prepared = manager.spectral_sources_ledger(references_only=True)
        cls.initial = manager.initial_spectral_sources_ledger()
        cls.first = read(INITIAL / "assessment.json")
        cls.update = read(HERE / "overlap_means_1_11.json")
        cls.means = manager.means_ledger()
        cls.second = read(MEANS / "assessment.json")
        cls.step = read(HERE / "overlap_step_1_11.json")
        cls.stepped = manager.step_ledger()
        cls.third = read(STEP / "assessment.json")
        cls.trajectory = read(HERE / "overlap_trajectory_1_11.json")
        cls.fitted = manager.trajectory_ledger()
        cls.fourth = read(TRAJECTORY / "assessment.json")
        cls.induction = read(HERE / "overlap_induction_1_11.json")
        cls.inducted = manager.induction_ledger()
        cls.fifth = read(INDUCTION / "assessment.json")
        cls.witness = read(HERE / "overlap_witness_1_11.json")
        cls.witnessed = manager.witness_ledger()
        cls.sixth = read(WITNESS / "assessment.json")
        cls.mass = read(HERE / "overlap_mass_1_11.json")
        cls.calibrated = manager.mass_ledger()
        cls.seventh = read(MASS / "assessment.json")
        cls.mixed = read(HERE / "overlap_mixed_1_11.json")
        cls.ledger = read(HERE / "ledger.json")
        cls.raw = (HERE / "assessment.json").read_bytes()
        cls.after = json.loads(cls.raw, parse_float=Fraction)
        cls.plan = read(HERE / "spectral_sources_1_11.json")
        cls.routes = set(NATIVE + ACTIVE)

    def test_publication_chain_and_generated_bytes(self):
        self.assertEqual(self.old, manager.ordered_ward_ledger())
        self.assertEqual(self.ledger, manager.spectral_sources_ledger())
        self.assertEqual(self.ledger["scoring_revision"]["prior_graded_revision"], self.old["scoring_revision"])
        self.assertEqual(self.ledger["scoring_revision_history"],
                         self.old["scoring_revision_history"] + [self.old["scoring_revision"]])
        for folder, document in ((BEFORE, self.old), (HERE, self.ledger)):
            self.assertEqual(manager.validate(document), [])
            self.assertEqual((manager.exact_json(document) + "\n").encode(), (folder / "ledger.json").read_bytes())
            for path, content in manager.products(document).items():
                self.assertEqual(content.encode(), (folder / path).read_bytes(), path)
        for name, blob in manager.SPECTRAL_PINS.items():
            self.assertEqual(manager.git_blob((BEFORE / name).read_bytes()), blob)
        source = read(BEFORE / "project.json")["milestone_source"]
        self.assertEqual(source["commit"], "62b70bba2676868d6d9f465b1bbaa3ed36ca23b8")
        pins.verify(read(ROOT / "coordination/ordered_ward_assessment_pin_1_10.json"),
                    source["commit"], source["assessment_path"], source["assessment_blob"],
                    (BEFORE / "assessment.json").read_bytes())

    def test_readme_distinguishes_whole_milestones_and_proof_decisions(self):
        ledger = copy.deepcopy(self.ledger)
        actual = manager.render_readme(ledger, self.after)
        self.assertIn("Proof change | New completions |", actual)
        self.assertIn("Adjoint overlap has completed D02 and D05.", actual)
        self.assertNotIn("No route has completed a D or F milestone.", actual)
        nodes(ledger)["D02"]["routes"][ACTIVE[1]]["status"] = "partial"
        nodes(ledger)["F04"]["routes"][ACTIVE[0]]["status"] = "complete"
        altered = manager.render_readme(ledger, self.after)
        self.assertIn("Adjoint overlap has completed D05.", altered)
        self.assertIn("Wilson–Majorana has completed F04.", altered)
        self.assertNotIn("Adjoint overlap has completed D02", altered)

    def test_original_acceptances_and_absolute_budgets(self):
        for ledger in self.neutral, self.prepared, self.ledger:
            original = copy.deepcopy(ledger)
            by_id = nodes(original)
            for mid, units in UNITS.items():
                parent = by_id[mid]
                self.assertEqual(parent.pop("credit_divisor"), 5)
                self.assertTrue(parent.pop("credit_conjunction"))
                first, rest = parent.pop("credit_parts")
                self.assertEqual((first["id"], rest["id"]), (mid + ".1", mid + ".2"))
                self.assertEqual((first["credit_units"], rest["credit_units"]), (units, 4 * units))
                self.assertEqual(rest["acceptance"], parent["acceptance"] + [rest["scope_boundary"]])
                self.assertEqual(rest["depends_on_parts"], [first["id"]])
                self.assertEqual(parent, nodes(self.old)[mid])
            for key in ("routes", "categories", "scoring", "assessment_updates", "unscored_guardrails"):
                self.assertEqual(original[key], self.old[key])
            self.assertEqual(original["evidence"][:len(self.old["evidence"])], self.old["evidence"])
            all_parts = atoms(ledger)
            self.assertEqual(len(all_parts), 103)
            self.assertTrue(all(w > 0 for _, w in all_parts.values()))
            self.assertEqual([sum(w for key, (_, w) in all_parts.items() if key.startswith(letter))
                              for letter in "ABCDEF"], [10, 10, 25, 20, 20, 15])
        for mid, parent in nodes(self.old).items():
            live = nodes(self.ledger)[mid]
            for field in ("acceptance", "dependencies", "depends_on_parts", "route_acceptance"):
                self.assertEqual(live.get(field), parent.get(field))

    def test_zero_change_on_replay_and_on_reference_repairs(self):
        self.assertEqual(self.neutral["evidence"], self.old["evidence"])
        neutral = atoms(self.neutral)
        for mid, (node, weight) in atoms(self.old).items():
            if mid not in UNITS:
                self.assertEqual(neutral[mid], (node, weight))
                continue
            for suffix in (".1", ".2"):
                for route, state in node["routes"].items():
                    child = neutral[mid + suffix][0]["routes"][route]
                    self.assertNotIn("grade", child)
                    for field in ("status", "closure_evidence"):
                        self.assertEqual(child[field], state[field])
        with self.assertRaisesRegex(ValueError, "direct analytic evidence"):
            manager.assess(self.neutral)
        split = manager.assess_graded(self.neutral, frozen_availability=True)
        repaired = manager.assess(self.prepared)
        for current in split, repaired:
            self.assertEqual(current["scoring_revision"]["proof_decisions"], [])
            for key in ("route_scores", "main_only_route_scores", "route_scores_rational",
                        "main_only_route_scores_rational", "route_credit_breakdown", "status_counts",
                        "cross_route_coverage", "main_only_cross_route_coverage", "main_only_headline_score",
                        "headline_score", "graded_status_reassessments", "main_publication", "assessment_updates"):
                self.assertEqual(current[key], self.before[key], key)
            for row, old in zip(current["categories"], self.before["categories"], strict=True):
                self.assertEqual(row["scores"], old["scores"])
        for key in ("categories", "grade_counts", "atomic_status_counts", "refined_milestones"):
            self.assertEqual(repaired[key], split[key])
        self.assertEqual(self.before["atomic_gate_count"], 97)
        self.assertEqual(split["atomic_gate_count"], 103)

    def test_evidence_deficit_and_active_proof_rule(self):
        audit = self.after["direct_evidence_audit"]
        self.assertEqual(audit["active_routes"], list(ACTIVE))
        self.assertEqual(audit["historical_routes"], list(NATIVE))
        amounts = {ACTIVE[0]: (Fraction(61, 10), Fraction(61, 10)), ACTIVE[1]: (0, Fraction(3, 2)),
                   NATIVE[0]: (Fraction(143, 10),) * 2, NATIVE[1]: (Fraction(59, 5),) * 2}
        for route, expected in amounts.items():
            for key, old in zip(("empty", "no_proof_note"), expected, strict=True):
                self.assertEqual(audit["frozen"][route][key]["credit"], manager.rational_record(old))
                self.assertEqual(audit["live"][route][key]["credit"],
                                 manager.rational_record(0 if route in ACTIVE else old))
        self.assertEqual(audit["frozen"][ACTIVE[1]]["no_proof_note"]["atoms"], ["C14", "C18"])
        self.assertEqual(audit["frozen"][ACTIVE[0]]["empty"]["atoms"],
                         ["B08.5", "C14", "D01", "D02.2", "D06", "D07", "D10", "E10.2", "E12.2"])
        catalog = index(self.ledger["evidence"])
        for route in ACTIVE:
            for part, _ in atoms(self.ledger).values():
                state = part["routes"][route]
                if GRADES[state["status"]]:
                    self.assertIn("proof_note", {catalog[r["source"]]["kind"] for r in state["closure_evidence"]})
            for refs in ([], [{"source": self.after["scoring_revision"]["scope_review"]}]):
                bad = copy.deepcopy(self.ledger)
                state = nodes(bad)["D10.2"]["routes"][route]
                state["closure_evidence"] = refs
                if not refs:
                    self.assertFalse(manager.on_main(state, catalog))
                    self.assertTrue(manager.historical_on_main(state, catalog))
                with self.assertRaisesRegex(ValueError, "direct analytic evidence"):
                    manager.assess(bad)
                self.assertTrue(manager.validate(bad))

    def test_recount_all_leaves_and_default_changes(self):
        old, prepared, live = (atoms(d) for d in (self.neutral, self.prepared, self.initial))
        catalog = index(self.initial["evidence"])
        changed = {}
        repairs = set()
        for route in self.routes:
            score = main = complete = Fraction(0)
            subtotal = dict.fromkeys("ABCDEF", Fraction(0))
            for atom, (node, w) in live.items():
                state = node["routes"][route]
                self.assertNotIn("grade", state)
                inherited = old[atom][0]["routes"][route]
                ready = prepared[atom][0]["routes"][route]
                self.assertEqual(inherited["status"], ready["status"])
                grade = GRADES[state["status"]]
                score += grade * w
                subtotal[atom[0]] += grade * w
                if grade == 1:
                    complete += w
                refs = state["closure_evidence"]
                if ((route in NATIVE or refs) and
                        all(catalog[r["source"]]["availability"] == "assessed_main" for r in refs)):
                    main += grade * w
                if inherited["status"] != state["status"]:
                    self.assertEqual((inherited["status"], state["status"]), ("partial", "complete"))
                    changed[route, atom] = w
                elif inherited != state:
                    self.assertEqual(state["status"], "partial")
                    self.assertEqual(ready, dict(state, next_action=ready["next_action"]))
                    self.assertEqual(refs[:len(inherited["closure_evidence"])], inherited["closure_evidence"])
                    repairs.add((route, atom))
                else:
                    self.assertEqual(ready, inherited)
            self.assertEqual(self.first["route_scores"][route], score)
            self.assertEqual(self.first["main_only_route_scores"][route], main)
            self.assertEqual(self.first["route_credit_breakdown"][route],
                             dict(completed_weight=complete, graded_incomplete_credit=score - complete))
            self.assertEqual(subtotal, {g["id"]: g["scores"][route] for g in self.first["categories"]})
            gain = sum(w for (r, _), w in WINNERS.items() if r == route) * Fraction(1, 2)
            self.assertEqual(score - self.before["route_scores"][route], gain)
            self.assertEqual(complete - self.before["route_credit_breakdown"][route]["completed_weight"], 2 * gain)
        self.assertEqual(changed, WINNERS)
        self.assertEqual(len(repairs), 19)
        self.assertEqual(repairs, {(x["route"], x["atom"]) for x in self.plan["partial_evidence"]})
        self.assertEqual([self.first["route_scores"][r] for r in ACTIVE], [Fraction(727, 10), Fraction(364, 5)])
        self.assertEqual(self.first["explicit_grade_count"], 0)
        for prefix in ("", "main_only_"):
            self.assertEqual(self.first[prefix + "headline_score"], Fraction(364, 5))
            self.assertEqual(self.first[prefix + "cross_route_coverage"], 73)

    def test_exact_scopes_and_source_membership(self):
        rev = self.first["scoring_revision"]
        refs = index(self.initial["evidence"])
        text = " ".join((HERE / "spectral_sources_1_11.md").read_text().split())
        decision = (HERE / "spectral_sources_scope_1_11.md").read_text()
        self.assertEqual(set(self.plan["criteria"]), set(UNITS))
        self.assertEqual(rev["criterion_reviewer"], "/root/map111_criterion")
        self.assertIn(rev["criterion_reviewer"], decision)
        for spec in self.plan["criteria"].values():
            for clause in spec["acceptance"] + [spec["remaining_scope"]]:
                self.assertIn(clause, text)
        ids = dict(self.plan["retained_references"])
        self.assertEqual({int(k) for k in self.plan["packets"]},
                         {755, 756, 777, 779, 782, 783, 785, 786, 788, 789, 790, 791})
        for number, packet in self.plan["packets"].items():
            for key, item in packet["sources"].items():
                self.assertNotIn(key, ids)
                ids[key] = packet["commit"] + ":" + item["path"]
                self.assertEqual(refs[ids[key]]["pull_request"], int(number))
                self.assertEqual(refs[ids[key]]["commit"], packet["commit"])
        for identity in ids.values():
            source = refs[identity]
            self.assertEqual(source["blob_sha"], manager.git_blob((ROOT / source["path"]).read_bytes()))
            self.assertEqual(source["availability"], "assessed_main")
        self.assertEqual(rev["scope_review"], ids["spectral_sources_scope_1_11"])
        self.assertEqual(rev["criteria"], ids["spectral_sources_1_11"])
        self.assertEqual(len(rev["proof_decisions"]), 11)
        for row, result in zip(self.plan["decisions"], rev["proof_decisions"], strict=True):
            proof = self.plan["packets"][row["packet"]]["commit"]
            self.assertIn(proof, decision)
            self.assertEqual(result, dict(route=row["route"], atom=row["atom"], proof_commit=proof,
                             scope_review=rev["scope_review"], reviewer=row["reviewer"], prior_grade=Fraction(1, 2),
                             weight=WINNERS[row["route"], row["atom"]], grade=1))
        current = atoms(self.initial)
        for row in self.plan["partial_evidence"] + self.plan["decisions"]:
            route, atom = row["route"], row["atom"]
            state = current[atom][0]["routes"][route]
            self.assertIn(row["reviewer"], decision)
            prefix = "wilson" if route == ACTIVE[0] else "overlap"
            self.assertEqual(row["reviewer"], "/root/map111_" + prefix + "_scope")
            self.assertTrue(all(key.startswith(prefix + "_") for key in row["references"]))
            sources = [ref["source"] for ref in state["closure_evidence"]]
            self.assertEqual(sources[-1], rev["scope_review"])
            self.assertEqual(state["closure_evidence"][-1]["sections"], row["scope_section"])
            expected = [ids[key] for key in row["references"]]
            if "packet" in row:
                self.assertEqual(sources[:-1], expected)
                self.assertEqual(state["hypothesis_checks"], row["hypotheses"])
                self.assertEqual(state["excluded_claims"], [row["excluded"]])
            else:
                self.assertTrue(set(expected) <= set(sources))
                self.assertEqual(state["closure_note"], row["claim"])
                self.assertEqual(state["remaining_condition"], row["remainder"])
            if route == ACTIVE[1] and atom in ("D06.2", "D07.2", "D10.2"):
                self.assertIn(ids["overlap_slice_limits_dec23"], sources)
        self.assertEqual(current["C14.1"][0]["routes"][ACTIVE[1]]["status"], "partial")

    def test_reject_ledger_substitutions(self):
        for mode in ("remainder", "weight", "receipt", "grade", "partial", "history", "duplicate", "overlap"):
            bad = copy.deepcopy(self.ledger)
            row = nodes(bad)
            rev = bad["scoring_revision"]
            if mode == "remainder":
                row["C14.2"]["acceptance"].pop(0)
            elif mode == "weight":
                row["D01.1"]["credit_units"] = 3
                row["D01.2"]["credit_units"] = 7
            elif mode == "receipt":
                rev["implementation_review"] = rev["prior_graded_revision"]["implementation_review"]
            elif mode == "grade":
                row["D10.2"]["routes"][ACTIVE[0]]["grade"] = Fraction(3, 4)
            elif mode == "partial":
                row["D07.2"]["routes"][ACTIVE[1]]["closure_evidence"].pop()
            elif mode == "history":
                row["E16.1"]["routes"][ACTIVE[1]]["closure_evidence"].pop()
            elif mode == "duplicate":
                rev["proof_decisions"].append(rev["proof_decisions"][0])
            else:
                row["C14.1"]["routes"][ACTIVE[1]]["status"] = "partial"
            with self.subTest(mode=mode):
                self.assertTrue(manager.validate(bad))

    def test_coordination_rejects_inconsistent_snapshots(self):
        self.assertEqual(coord.validate_spectral_sources_assessment(self.after, self.routes), self.before)
        for mode in ("double", "grade", "overlap", "native", "count", "audit", "prior", "order", "scope",
                     "reviewer", "proof", "availability", "main", "coverage", "lost"):
            bad = copy.deepcopy(self.after)
            rev = bad["scoring_revision"]
            first = rev["proof_decisions"][0]
            if mode == "double":
                bad["refined_milestones"]["D10"]["route_credit"][ACTIVE[0]] += Fraction(1, 5)
            elif mode == "grade":
                first["grade"] = True
            elif mode == "overlap":
                first["route"] = ACTIVE[1]
            elif mode == "native":
                first["route"] = NATIVE[0]
            elif mode == "count":
                bad["atomic_gate_count"] -= 1
            elif mode == "audit":
                bad["direct_evidence_audit"]["frozen"][ACTIVE[0]]["empty"]["atoms"].pop()
            elif mode == "prior":
                rev["prior_graded_revision"]["proof_decisions"].pop()
            elif mode == "order":
                rev["proof_decisions"].reverse()
            elif mode == "scope":
                first["scope_review"] = rev["criteria"]
            elif mode == "reviewer":
                first["reviewer"] = "/root"
            elif mode == "proof":
                first["proof_commit"] = rev["parent_commit"]
            elif mode == "availability":
                bad["direct_evidence_audit"]["live"][ACTIVE[1]]["no_proof_note"]["credit"]["numerator"] = 1
            elif mode == "main":
                bad["main_only_route_scores"][ACTIVE[0]] -= Fraction(1, 10)
            elif mode == "coverage":
                bad["main_only_cross_route_coverage"] += Fraction(1, 5)
            else:
                rev["proof_decisions"].pop()
            with self.subTest(mode=mode), self.assertRaises(coord.Invalid):
                coord.validate_spectral_sources_assessment(bad, self.routes)

    def test_coordination_reads_the_actual_proof_lists(self):
        original = Path.read_bytes
        for mode in ("missing", "scope", "wrong", "budget", "source", "overlap", "exclusions", "means_scope",
                     "step_scope", "step_exclusions", "step_hypotheses", "step_omission", "step_weight",
                     "fit_scope", "fit_exclusions", "fit_hypotheses", "fit_omission", "fit_weight",
                     "induct_scope", "induct_exclusions", "induct_hypotheses", "induct_omission", "induct_weight",
                     "witness_scope", "witness_exclusions", "witness_hypotheses", "witness_omission", "witness_weight",
                     "mass_scope", "mass_exclusions", "mass_hypotheses", "mass_omission", "mass_weight",
                     "mass_parent", "mass_grade", "mass_total",
                     "mixed_scope", "mixed_exclusions", "mixed_hypotheses", "mixed_omission", "mixed_weight",
                     "mixed_parent", "mixed_grade", "mixed_total"):
            bad = copy.deepcopy(self.ledger)
            refs = nodes(bad)["D07.2"]["routes"][ACTIVE[1]]["closure_evidence"]
            if mode == "missing":
                refs.clear()
            elif mode == "scope":
                refs[-1]["sections"] = "2"
            elif mode == "wrong":
                refs[-2]["source"] = refs[0]["source"]
            elif mode == "budget":
                nodes(bad)["D07.2"]["credit_units"] += 1
            elif mode.startswith(("step_", "fit_", "induct_", "witness_", "mass_", "mixed_")):
                gate, change = mode.split("_")
                node = nodes(bad)[{"step": "C15", "fit": "C16", "induct": "C17", "witness": "D05",
                                   "mass": "B08.5", "mixed": "D02.2"}[gate]]
                state = node["routes"][ACTIVE[1]]
                if change == "scope":
                    state["completion_status_review"] = self.after["scoring_revision"]["scope_review"]
                elif change == "exclusions":
                    state["excluded_claims"].clear()
                elif change == "hypotheses":
                    state["hypothesis_checks"].pop()
                elif change == "omission":
                    state["closure_evidence"].pop(1)
                elif change == "parent":
                    nodes(bad)[node["id"].split(".")[0]]["routes"][ACTIVE[1]]["status"] = "partial"
                elif change == "grade":
                    nodes(bad)[node["id"].split(".")[0]]["routes"][ACTIVE[1]]["grade"] = 1
                elif change == "total":
                    nodes(bad)[node["id"].split(".")[0]]["routes"][ACTIVE[1]]["closure_evidence"].clear()
                else:
                    node["credit_units" if gate in ("mass", "mixed") else "weight"] += 1
            else:
                state = nodes(bad)["C14.1"]["routes"][ACTIVE[1]]
                if mode == "source":
                    bad["evidence"][-1]["kind"] = "verification_script"
                elif mode == "overlap":
                    state["closure_evidence"] = refs
                elif mode == "exclusions":
                    state["excluded_claims"] = []
                else:
                    state["closure_evidence"][-1]["sections"] = "2"
            data = manager.exact_json(bad).encode()

            def substitute(path):
                return data if path == HERE / "ledger.json" else original(path)

            with self.subTest(mode=mode), patch.object(Path, "read_bytes", substitute), self.assertRaises(coord.Invalid):
                coord.validate_spectral_sources_assessment(self.after, self.routes)

    def test_initial_assessment_and_proof_membership(self):
        self.assertEqual(manager.assess(self.initial), self.first)
        for doc, key in [(self.initial, "previous_ledger_blob"), (self.first, "previous_assessment_blob")]:
            self.assertEqual(manager.git_blob((manager.exact_json(doc) + "\n").encode()), self.update[key])
        source = read(INITIAL / "project.json")["milestone_source"]
        self.assertEqual(source["commit"], "e61d4204ad0493521be96f5ac600d6e2e02903ec")
        pins.verify(read(ROOT / "coordination/spectral_sources_assessment_pin_1_11.json"), source["commit"],
                    source["assessment_path"], source["assessment_blob"], (INITIAL / "assessment.json").read_bytes())
        pins.verify_means_inputs(self.update)
        for mode in ("tree", "source", "initial", "project", "scope"):
            bad = copy.deepcopy(self.update)
            packet = bad["packets"]["overlap_means"]["sources"]
            if mode == "tree":
                bad["tree"] = "a"*40
            elif mode == "source":
                packet["overlap_folded_means_dec24"]["path"] = packet["overlap_folded_pair_dec24"]["path"]
            elif mode == "initial":
                bad["previous_assessment_blob"] = "a"*40
            elif mode == "project":
                bad["previous_project_blob"] = "a"*40
            else:
                packet["overlap_folded_scope_dec24"]["blob_sha"] = "a"*40
            with self.subTest(mode=mode), self.assertRaises(ValueError):
                pins.verify_means_inputs(bad)

    def test_means_delta_and_no_other_award(self):
        before, after = atoms(self.initial), atoms(self.means)
        self.assertEqual(set(before), set(after))
        rev = self.second["scoring_revision"]
        previous = self.first["scoring_revision"]
        self.assertEqual(rev["proof_decisions"][:-1], previous["proof_decisions"])
        self.assertEqual(rev["overlap_means_update"]["previous_implementation_review"],
                         previous["implementation_review"])
        self.assertEqual(self.second["direct_evidence_audit"], self.first["direct_evidence_audit"])
        route = ACTIVE[1]
        packet = self.update["packets"]["overlap_means"]
        self.assertEqual(packet["pull_request"], 803)
        self.assertEqual(packet["commit"], "011fbd4f212aa108484f4cebfe979667a53fb7ae")
        row, = self.update["decisions"]
        ids = {key: packet["commit"] + ":" + record["path"] for key, record in packet["sources"].items()}
        scope = ids["overlap_folded_scope_dec24"]
        self.assertEqual(rev["proof_decisions"][-1], dict(route=route, atom="C14.1", proof_commit=packet["commit"],
                         scope_review=scope, reviewer="/root/heat_audit", prior_grade=Fraction(1, 2),
                         weight=Fraction(2, 5), grade=1))
        self.assertEqual(self.initial["evidence"], self.means["evidence"][:len(self.initial["evidence"])])
        self.assertEqual(set(index(self.means["evidence"])) - set(index(self.initial["evidence"])), set(ids.values()))
        state = after["C14.1"][0]["routes"][route]
        self.assertEqual(state["status"], "complete")
        self.assertEqual([r["source"] for r in state["closure_evidence"]], [ids[k] for k in row["references"]] + [scope])
        self.assertEqual(state["hypothesis_checks"], row["hypotheses"])
        self.assertEqual(state["excluded_claims"], [row["excluded"]])
        self.assertIn("overlap_folded_means_dec24", row["references"])
        self.assertIn("overlap_folded_vacuum_dec24", row["references"])
        self.assertEqual(after["C14.2"][0]["routes"][route]["status"], "partial")
        reverted = copy.deepcopy(self.means)
        nodes(reverted)["C14.1"]["routes"][route] = before["C14.1"][0]["routes"][route]
        self.assertEqual(reverted["milestones"], self.initial["milestones"])
        for name in self.routes:
            gain = Fraction(1, 5) if name == route else 0
            score = sum(weight * GRADES[node["routes"][name]["status"]] for node, weight in after.values())
            self.assertEqual(self.second["route_scores"][name], score)
            for prefix in ("", "main_only_"):
                self.assertEqual(self.second[prefix + "route_scores"][name],
                                 self.first[prefix + "route_scores"][name] + gain)
                self.assertEqual(self.second[prefix + "cross_route_coverage"], self.first[prefix + "cross_route_coverage"])
                self.assertEqual(self.second[prefix + "headline_score"], 73)
            self.assertEqual(self.second["route_credit_breakdown"][name]["completed_weight"],
                             self.first["route_credit_breakdown"][name]["completed_weight"] + 2*gain)

    def test_means_publication_and_step_sources(self):
        self.assertEqual(manager.assess(self.means), self.second)
        for doc, key in [(self.means, "previous_ledger_blob"), (self.second, "previous_assessment_blob")]:
            self.assertEqual(manager.git_blob((manager.exact_json(doc) + "\n").encode()), self.step[key])
        source = read(MEANS / "project.json")["milestone_source"]
        self.assertEqual(source["commit"], "25862652829a55930a2192da7e8360da91c0c7e9")
        args = source["commit"], source["assessment_path"], source["assessment_blob"], (MEANS / "assessment.json").read_bytes()
        proof = read(ROOT / "coordination/overlap_means_assessment_pin_1_11.json")
        pins.verify(proof, *args)
        for i in range(len(proof["trees"])):
            altered = copy.deepcopy(proof)
            altered["trees"][i] = altered["trees"][i][4:]
            with self.assertRaises(ValueError):
                pins.verify(altered, *args)
        pins.verify_step_inputs(self.step)
        packet = self.step["packets"]["overlap_step"]
        self.assertEqual(len(packet["sources"]), 20)
        for key in packet["sources"]:
            altered = copy.deepcopy(self.step)
            altered["packets"]["overlap_step"]["sources"][key]["blob_sha"] = "a"*40
            with self.subTest(key=key), self.assertRaises(ValueError):
                pins.verify_step_inputs(altered)
        for key in ("previous_project_blob", "previous_assessment_blob", "main", "tree"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                pins.verify_step_inputs(dict(self.step, **{key: "a"*40}))

    def test_step_publication_and_trajectory_sources(self):
        self.assertEqual(manager.assess(self.stepped), self.third)
        for doc, key in [(self.stepped, "previous_ledger_blob"), (self.third, "previous_assessment_blob")]:
            self.assertEqual(manager.git_blob((manager.exact_json(doc) + "\n").encode()), self.trajectory[key])
        source = read(STEP / "project.json")["milestone_source"]
        self.assertEqual(source["commit"], "f9950ee6749688feb01ea2bbe0ffffd3cbb7163b")
        args = source["commit"], source["assessment_path"], source["assessment_blob"], (STEP / "assessment.json").read_bytes()
        proof = read(ROOT / "coordination/overlap_step_assessment_pin_1_11.json")
        pins.verify(proof, *args)
        for i in range(len(proof["trees"])):
            altered = copy.deepcopy(proof)
            altered["trees"][i] = altered["trees"][i][4:]
            with self.assertRaises(ValueError):
                pins.verify(altered, *args)
        pins.verify_trajectory_inputs(self.trajectory)
        packet = self.trajectory["packets"]["overlap_trajectory"]
        self.assertEqual(len(packet["sources"]), 30)
        for key in packet["sources"]:
            altered = copy.deepcopy(self.trajectory)
            altered["packets"]["overlap_trajectory"]["sources"][key]["blob_sha"] = "a"*40
            with self.subTest(key=key), self.assertRaises(ValueError):
                pins.verify_trajectory_inputs(altered)
        for key in ("previous_project_blob", "previous_assessment_blob", "main", "tree"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                pins.verify_trajectory_inputs(dict(self.trajectory, **{key: "a"*40}))

    def test_tree_entries_consume_every_record(self):
        blob = bytes(range(20))
        first = b"40000 a\0" + blob
        other = b"100644 a b\0" + blob[::-1]
        last = b"100644 z\0" + b"\0"*20
        raw = first + other + last
        self.assertEqual(pins.tree_entry(raw, "a"), (b"40000", blob.hex()))
        self.assertEqual(pins.tree_entry(raw, "a b"), (b"100644", blob[::-1].hex()))
        self.assertEqual(pins.tree_entry(raw, "z"), (b"100644", "00"*20))
        for bad in [b"", other, raw + first, raw + b"1\0" + blob, raw + b"1 \0" + blob,
                    *(raw + other[:i] for i in range(1, len(other)))]:
            with self.subTest(size=len(bad)), self.assertRaises(ValueError):
                pins.tree_entry(bad, "a")

    def test_trajectory_publication_and_induction_sources(self):
        self.assertEqual(manager.assess(self.fitted), self.fourth)
        for doc, key in [(self.fitted, "previous_ledger_blob"), (self.fourth, "previous_assessment_blob")]:
            self.assertEqual(manager.git_blob((manager.exact_json(doc) + "\n").encode()), self.induction[key])
        source = read(TRAJECTORY / "project.json")["milestone_source"]
        self.assertEqual(source["commit"], "e88f2ebbe9db5e05b966062307bcaafb10df5270")
        args = source["commit"], source["assessment_path"], source["assessment_blob"], (TRAJECTORY / "assessment.json").read_bytes()
        proof = read(ROOT / "coordination/overlap_trajectory_assessment_pin_1_11.json")
        pins.verify(proof, *args)
        for i in range(len(proof["trees"])):
            altered = copy.deepcopy(proof)
            altered["trees"][i] = altered["trees"][i][4:]
            with self.assertRaises(ValueError):
                pins.verify(altered, *args)
        pins.verify_induction_inputs(self.induction)
        packet = self.induction["packets"]["overlap_induction"]
        self.assertEqual(len(packet["sources"]), 40)
        for key in packet["sources"]:
            altered = copy.deepcopy(self.induction)
            altered["packets"]["overlap_induction"]["sources"][key]["blob_sha"] = "a"*40
            with self.subTest(key=key), self.assertRaises(ValueError):
                pins.verify_induction_inputs(altered)
        for key in ("previous_project_blob", "previous_assessment_blob", "main", "tree"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                pins.verify_induction_inputs(dict(self.induction, **{key: "a"*40}))

    def test_induction_publication_and_witness_sources(self):
        self.assertEqual(manager.assess(self.inducted), self.fifth)
        for doc, key in [(self.inducted, "previous_ledger_blob"), (self.fifth, "previous_assessment_blob")]:
            self.assertEqual(manager.git_blob((manager.exact_json(doc) + "\n").encode()), self.witness[key])
        source = read(INDUCTION / "project.json")["milestone_source"]
        self.assertEqual(source["commit"], "ca3af32ac2fc2187ac5d5071c4f61bacd26fdef6")
        args = source["commit"], source["assessment_path"], source["assessment_blob"], (INDUCTION / "assessment.json").read_bytes()
        proof = read(ROOT / "coordination/overlap_induction_assessment_pin_1_11.json")
        pins.verify(proof, *args)
        for i in range(len(proof["trees"])):
            altered = copy.deepcopy(proof)
            altered["trees"][i] = altered["trees"][i][4:]
            with self.assertRaises(ValueError):
                pins.verify(altered, *args)
        pins.verify_witness_inputs(self.witness)
        packet = self.witness["packets"]["overlap_witness"]
        self.assertEqual(len(packet["sources"]), 20)
        for key in packet["sources"]:
            altered = copy.deepcopy(self.witness)
            altered["packets"]["overlap_witness"]["sources"][key]["blob_sha"] = "a"*40
            with self.subTest(key=key), self.assertRaises(ValueError):
                pins.verify_witness_inputs(altered)
        for key in ("previous_project_blob", "previous_assessment_blob", "main", "tree"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                pins.verify_witness_inputs(dict(self.witness, **{key: "a"*40}))

    def test_witness_publication_and_mass_sources(self):
        self.assertEqual(manager.assess(self.witnessed), self.sixth)
        for doc, key in [(self.witnessed, "previous_ledger_blob"), (self.sixth, "previous_assessment_blob")]:
            self.assertEqual(manager.git_blob((manager.exact_json(doc) + "\n").encode()), self.mass[key])
        source = read(WITNESS / "project.json")["milestone_source"]
        self.assertEqual(source["commit"], "f69116d2bd07f4f033ff6450c956777359a01615")
        args = source["commit"], source["assessment_path"], source["assessment_blob"], (WITNESS / "assessment.json").read_bytes()
        proof = read(ROOT / "coordination/overlap_witness_assessment_pin_1_11.json")
        pins.verify(proof, *args)
        for i in range(len(proof["trees"])):
            altered = copy.deepcopy(proof)
            altered["trees"][i] = altered["trees"][i][4:]
            with self.assertRaises(ValueError):
                pins.verify(altered, *args)
        pins.verify_mass_inputs(self.mass)
        packet = self.mass["packets"]["overlap_mass"]
        self.assertEqual(len(packet["sources"]), 22)
        for key in packet["sources"]:
            altered = copy.deepcopy(self.mass)
            altered["packets"]["overlap_mass"]["sources"][key]["blob_sha"] = "a"*40
            with self.subTest(key=key), self.assertRaises(ValueError):
                pins.verify_mass_inputs(altered)
        for key in ("previous_project_blob", "previous_assessment_blob", "main", "tree"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                pins.verify_mass_inputs(dict(self.mass, **{key: "a"*40}))

    def test_mass_publication_and_mixed_sources(self):
        self.assertEqual(manager.assess(self.calibrated), self.seventh)
        for doc, key in [(self.calibrated, "previous_ledger_blob"), (self.seventh, "previous_assessment_blob")]:
            self.assertEqual(manager.git_blob((manager.exact_json(doc) + "\n").encode()), self.mixed[key])
        source = read(MASS / "project.json")["milestone_source"]
        self.assertEqual(source["commit"], "40464c5d989d326ba2de6174b83f709ebf0fc2f0")
        args = source["commit"], source["assessment_path"], source["assessment_blob"], (MASS / "assessment.json").read_bytes()
        proof = read(ROOT / "coordination/overlap_mass_assessment_pin_1_11.json")
        pins.verify(proof, *args)
        for i in range(len(proof["trees"])):
            altered = copy.deepcopy(proof)
            altered["trees"][i] = altered["trees"][i][4:]
            with self.assertRaises(ValueError):
                pins.verify(altered, *args)
        pins.verify_mixed_inputs(self.mixed)
        packet = self.mixed["packets"]["overlap_mixed"]
        self.assertEqual(len(packet["sources"]), 13)
        for key in packet["sources"]:
            altered = copy.deepcopy(self.mixed)
            altered["packets"]["overlap_mixed"]["sources"][key]["blob_sha"] = "a"*40
            with self.subTest(key=key), self.assertRaises(ValueError):
                pins.verify_mixed_inputs(altered)
        for key in ("previous_project_blob", "previous_assessment_blob", "main", "tree"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                pins.verify_mixed_inputs(dict(self.mixed, **{key: "a"*40}))

    def test_direct_step_and_no_other_change(self):
        self.check_direct_change(self.means, self.stepped, self.second, self.third, self.step, "overlap_step",
                                 "C15", 816, "029581715c6846f4ef5af83365bbf69eb648b214", 74,
                                 "overlap_full_activities_scope_dec24", {"check_overlap_full_activities_dec24"})

    def test_direct_trajectory_and_no_other_change(self):
        self.check_direct_change(self.stepped, self.fitted, self.third, self.fourth, self.trajectory, "overlap_trajectory",
                                 "C16", 820, "89c18ddf0263a58947c15cb660b36d81944c4e8b", 75,
                                 "overlap_occupied_scope_dec24",
                                 {"check_overlap_occupied_" + k + "_dec24" for k in ("words", "regions", "stationary", "fit")})

    def test_direct_induction_and_no_other_change(self):
        self.check_direct_change(self.fitted, self.inducted, self.fourth, self.fifth, self.induction, "overlap_induction",
                                 "C17", 824, "ef3514424b29970c2e50f6cb9812fc42ffcdff8e", 76,
                                 "overlap_division_scope_dec25", {"check_overlap_division_" + k for k in
                                                                 ("collision_dec25", "retained_dec25",
                                                                  "square_dec24", "joint_dec24")})

    def test_direct_witness_and_no_other_change(self):
        self.check_direct_change(self.inducted, self.witnessed, self.fifth, self.sixth, self.witness, "overlap_witness",
                                 "D05", 826, "d632a332034575a8b6675793d5977746103bb324", 77,
                                 "overlap_spectrum_scope_dec25", {"check_overlap_spectrum_" + k + "_dec25"
                                                                 for k in ("witness", "exterior")})

    def test_final_mass_leaf_and_aggregate_once(self):
        self.check_conjunction(
            self.witnessed, self.calibrated, self.sixth, self.seventh, self.mass, "overlap_mass",
            828, "fa5e0d36e373b01952b391adfb7ee3b9868d26a5", "overlap_charged_",
            "calibration residue action scalar ball bare refit charge transport powers measures reviews checks",
            "B08", "B08.5", 1, Fraction(1, 10), Fraction(771, 10))

    def test_final_mixed_leaf_and_aggregate_once(self):
        self.check_conjunction(
            self.calibrated, self.ledger, self.seventh, self.after, self.mixed, "overlap_mixed",
            830, "99fabaa6358c94d304ef8b7bf80f935106373b6e", "overlap_mixed_",
            "equation local paths raw density sewing family saturation expanding reviews",
            "D02", "D02.2", 2, Fraction(4, 5), Fraction(779, 10))

    def check_conjunction(self, old, new, earlier, later, plan, name, pr, commit, prefix, labels,
                          parent, atom, total, increment, headline):
        route = ACTIVE[1]
        packet = plan["packets"][name]
        self.assertEqual((packet["pull_request"], packet["commit"]), (pr, commit))
        ids = {key: commit + ":" + rec["path"] for key, rec in packet["sources"].items()}
        scope = ids[prefix + "scope_dec25"]
        self.assertEqual(old["evidence"], new["evidence"][:len(old["evidence"])])
        self.assertEqual(set(index(new["evidence"])) - set(index(old["evidence"])), set(ids.values()))
        row, = plan["decisions"]
        self.assertEqual(row["references"], [prefix + label + "_dec25" for label in labels.split()])
        review = later["scoring_revision"]
        prior = earlier["scoring_revision"]
        self.assertEqual(review["proof_decisions"][:-1], prior["proof_decisions"])
        self.assertEqual(review[name + "_update"]["previous_implementation_review"], prior["implementation_review"])
        self.assertEqual(review["proof_decisions"][-1], dict(route=route, atom=atom, proof_commit=commit,
                         scope_review=scope, reviewer="/root/folded_review", prior_grade=Fraction(1, 2),
                         weight=2*increment, grade=1))
        reverted = copy.deepcopy(new)
        for key in (parent, atom):
            before = nodes(old)[key]["routes"][route]
            state = nodes(new)[key]["routes"][route]
            self.assertEqual((before["status"], state["status"]), ("partial", "complete"))
            self.assertNotIn("grade", state)
            self.assertEqual(state["completion_status_review"], scope)
            finding = row["conjunction"]["finding"] if key == parent else row["finding"]
            self.assertEqual(state["closure_note"], finding)
            self.assertEqual([r["source"] for r in state["closure_evidence"]], [ids[k] for k in row["references"]] + [scope])
            self.assertEqual(state["hypothesis_checks"], row["hypotheses"])
            self.assertEqual(state["excluded_claims"], [row["excluded"]])
            nodes(reverted)[key]["routes"][route] = before
        self.assertEqual(reverted["milestones"], old["milestones"])
        self.assertTrue(all(part["routes"][route]["status"] == "complete"
                            for part, _ in manager.part_entries(nodes(new)[parent])))
        for key in ("direct_evidence_audit", "atomic_gate_count", "milestone_count", "explicit_grade_count"):
            self.assertEqual(later[key], earlier[key])
        refined = copy.deepcopy(earlier["refined_milestones"])
        group = refined[parent]
        self.assertEqual(group["route_credit"][route], total - increment)
        group["parent_route_statuses"][route] = "complete"
        group["part_route_statuses"][atom][route] = "complete"
        group["atomic_part_route_statuses"][atom][route] = "complete"
        group["atomic_part_route_grades"][atom][route] = "1"
        group["route_credit"][route] = total
        group["route_credit_rational"][route] = dict(numerator=total, denominator=1)
        self.assertEqual(refined, later["refined_milestones"])
        categories = copy.deepcopy(earlier["categories"])
        next(g for g in categories if g["id"] == parent[0])["scores"][route] += increment
        self.assertEqual(categories, later["categories"])
        for name in self.routes:
            gain = increment if name == route else 0
            score = sum(weight * GRADES[node["routes"][name]["status"]] for node, weight in atoms(new).values())
            self.assertEqual(later["route_scores"][name], score)
            for prefix in ("", "main_only_"):
                self.assertEqual(later[prefix + "route_scores"][name], earlier[prefix + "route_scores"][name] + gain)
                self.assertEqual(later[prefix + "cross_route_coverage"], earlier[prefix + "cross_route_coverage"] + increment)
                self.assertEqual(later[prefix + "headline_score"], headline)
            breakdown = earlier["route_credit_breakdown"][name].copy()
            breakdown["completed_weight"] += 2 * gain
            breakdown["graded_incomplete_credit"] -= gain
            self.assertEqual(later["route_credit_breakdown"][name], breakdown)
            for key in ("status_counts", "atomic_status_counts", "grade_counts"):
                counts = earlier[key][name].copy()
                counts["1/2" if key == "grade_counts" else "partial"] -= int(name == route)
                counts["1" if key == "grade_counts" else "complete"] += int(name == route)
                self.assertEqual(later[key][name], counts)
        for key in ("weight", "proof_commit", "scope_review", "reviewer", "atom", "route", "parent", "double", "nested"):
            bad = copy.deepcopy(self.after)
            decisions = bad["scoring_revision"]["proof_decisions"]
            target = bad["refined_milestones"][parent]
            if key == "parent":
                target["parent_route_statuses"][route] = "partial"
            elif key == "double":
                target["route_credit"][route] += 1
            elif key == "nested":
                target["atomic_part_route_statuses"][atom][route] = "partial"
            else:
                decision = next(d for d in decisions if d["atom"] == atom and d["route"] == route)
                decision[key] = decisions[0][key]
                self.assertNotEqual(bad, self.after)
            with self.subTest(key=key), self.assertRaises(coord.Invalid):
                coord.validate_spectral_sources_assessment(bad, self.routes)

    def check_direct_change(self, prior, current, earlier, later, plan, name, gate, pr, commit, total, scope_name, programs):
        before, after = atoms(prior), atoms(current)
        self.assertEqual(set(before), set(after))
        rev, old = later["scoring_revision"], earlier["scoring_revision"]
        self.assertEqual(rev["proof_decisions"][:-1], old["proof_decisions"])
        for key in old:
            if key.endswith("_update"):
                self.assertEqual(rev[key], old[key])
        self.assertEqual(rev[name + "_update"]["previous_implementation_review"], old["implementation_review"])
        route = ACTIVE[1]
        packet = plan["packets"][name]
        self.assertEqual(packet["pull_request"], pr)
        self.assertEqual(packet["commit"], commit)
        row, = plan["decisions"]
        ids = {k: packet["commit"] + ":" + record["path"] for k, record in packet["sources"].items()}
        scope = ids[scope_name]
        self.assertEqual(rev["proof_decisions"][-1], dict(route=route, atom=gate, proof_commit=packet["commit"],
                         scope_review=scope, reviewer="/root/folded_review", prior_grade=Fraction(1, 2), weight=2, grade=1))
        self.assertEqual(prior["evidence"], current["evidence"][:len(prior["evidence"])])
        self.assertEqual(set(index(current["evidence"])) - set(index(prior["evidence"])), set(ids.values()))
        self.assertEqual(set(row["references"]), set(ids) - programs - {scope_name})
        state = after[gate][0]["routes"][route]
        self.assertEqual((before[gate][0]["routes"][route]["status"], state["status"]), ("partial", "complete"))
        self.assertEqual(state["completion_status_review"], scope)
        self.assertEqual([r["source"] for r in state["closure_evidence"]], [ids[k] for k in row["references"]] + [scope])
        self.assertEqual(state["hypothesis_checks"], row["hypotheses"])
        self.assertEqual(state["excluded_claims"], [row["excluded"]])
        reverted = copy.deepcopy(current)
        nodes(reverted)[gate]["routes"][route] = before[gate][0]["routes"][route]
        self.assertEqual(reverted["milestones"], prior["milestones"])
        for key in ("direct_evidence_audit", "refined_milestones", "atomic_gate_count", "milestone_count"):
            self.assertEqual(later[key], earlier[key])
        for name in self.routes:
            gain = 1 if name == route else 0
            score = sum(weight * GRADES[node["routes"][name]["status"]] for node, weight in after.values())
            self.assertEqual(later["route_scores"][name], score)
            for prefix in ("", "main_only_"):
                self.assertEqual(later[prefix + "route_scores"][name], earlier[prefix + "route_scores"][name] + gain)
                self.assertEqual(later[prefix + "cross_route_coverage"], earlier[prefix + "cross_route_coverage"] + 1)
                self.assertEqual(later[prefix + "headline_score"], total)
            self.assertEqual(later["route_credit_breakdown"][name]["completed_weight"],
                             earlier["route_credit_breakdown"][name]["completed_weight"] + 2*gain)
            for key in ("status_counts", "atomic_status_counts", "grade_counts"):
                counts = earlier[key][name].copy()
                counts["1/2" if key == "grade_counts" else "partial"] -= gain
                counts["1" if key == "grade_counts" else "complete"] += gain
                self.assertEqual(later[key][name], counts)
        for key in ("weight", "proof_commit", "scope_review", "reviewer", "atom", "route"):
            bad = copy.deepcopy(self.after)
            decisions = bad["scoring_revision"]["proof_decisions"]
            decisions[len(rev["proof_decisions"]) - 1][key] = decisions[0][key]
            with self.subTest(key=key), self.assertRaises(coord.Invalid):
                coord.validate_spectral_sources_assessment(bad, self.routes)

    def test_receipt_and_published_membership(self):
        prior = manager.SPECTRAL_CODE_REVIEW
        pins.verify_review(prior, spectral=True)
        for key, value in dict(path=pins.WARD_REVIEW_PATH, reviewer="/root/map111_criterion", candidate="c"*40,
                               commit=self.plan["main"], blob_sha="a"*40).items():
            with self.subTest(key=key), patch.object(manager, "SPECTRAL_CODE_REVIEW", dict(prior, **{key: value})):
                with self.assertRaises(ValueError):
                    manager.spectral_sources_ledger()
                forged = copy.deepcopy(self.after)
                forged["scoring_revision"]["overlap_means_update"]["previous_implementation_review"][key] = value
                with self.assertRaises(coord.Invalid):
                    coord.validate_spectral_sources_assessment(forged, self.routes)
        prior = manager.MEANS_CODE_REVIEW
        pins.verify_review(prior, means=True)
        for key, value in dict(path=pins.WARD_REVIEW_PATH, reviewer="/root/heat_audit", candidate="c"*40,
                               commit=self.plan["main"], blob_sha="a"*40).items():
            with self.subTest(key=key), patch.object(manager, "MEANS_CODE_REVIEW", dict(prior, **{key: value})):
                with self.assertRaises(ValueError):
                    manager.spectral_sources_ledger()
                forged = copy.deepcopy(self.after)
                forged["scoring_revision"]["overlap_step_update"]["previous_implementation_review"][key] = value
                with self.assertRaises(coord.Invalid):
                    coord.validate_spectral_sources_assessment(forged, self.routes)
        with self.assertRaises(ValueError):
            pins.verify_review(manager.SPECTRAL_CODE_REVIEW, means=True)
        with self.assertRaises(ValueError):
            pins.verify_review(manager.SPECTRAL_CODE_REVIEW, spectral=True, means=True)
        prior = manager.STEP_CODE_REVIEW
        pins.verify_review(prior, step=True)
        for key, value in dict(path=pins.WARD_REVIEW_PATH, reviewer="/root/wrong_reviewer", candidate="c"*40,
                               commit=self.plan["main"], blob_sha="a"*40).items():
            with self.subTest(key=key), patch.object(manager, "STEP_CODE_REVIEW", dict(prior, **{key: value})):
                with self.assertRaises(ValueError):
                    manager.spectral_sources_ledger()
                forged = copy.deepcopy(self.after)
                forged["scoring_revision"]["overlap_trajectory_update"]["previous_implementation_review"][key] = value
                with self.assertRaises(coord.Invalid):
                    coord.validate_spectral_sources_assessment(forged, self.routes)
        with self.assertRaises(ValueError):
            pins.verify_review(manager.MEANS_CODE_REVIEW, step=True)
        with self.assertRaises(ValueError):
            pins.verify_review(prior, trajectory=True, step=True)
        prior = manager.TRAJECTORY_CODE_REVIEW
        pins.verify_review(prior, trajectory=True)
        for key, value in dict(path=pins.WARD_REVIEW_PATH, reviewer="/root/wrong_reviewer", candidate="c"*40,
                               commit=self.plan["main"], blob_sha="a"*40).items():
            with self.subTest(key=key), patch.object(manager, "TRAJECTORY_CODE_REVIEW", dict(prior, **{key: value})):
                with self.assertRaises(ValueError):
                    manager.spectral_sources_ledger()
                forged = copy.deepcopy(self.after)
                forged["scoring_revision"]["overlap_induction_update"]["previous_implementation_review"][key] = value
                with self.assertRaises(coord.Invalid):
                    coord.validate_spectral_sources_assessment(forged, self.routes)
        with self.assertRaises(ValueError):
            pins.verify_review(manager.STEP_CODE_REVIEW, trajectory=True)
        with self.assertRaises(ValueError):
            pins.verify_review(prior, induction=True, trajectory=True)
        prior = manager.INDUCTION_CODE_REVIEW
        pins.verify_review(prior, induction=True)
        for key, value in dict(path=pins.WARD_REVIEW_PATH, reviewer="/root/wrong_reviewer", candidate="c"*40,
                               commit=self.plan["main"], blob_sha="a"*40).items():
            with self.subTest(key=key), patch.object(manager, "INDUCTION_CODE_REVIEW", dict(prior, **{key: value})):
                with self.assertRaises(ValueError):
                    manager.spectral_sources_ledger()
                forged = copy.deepcopy(self.after)
                forged["scoring_revision"]["overlap_witness_update"]["previous_implementation_review"][key] = value
                with self.assertRaises(coord.Invalid):
                    coord.validate_spectral_sources_assessment(forged, self.routes)
        with self.assertRaises(ValueError):
            pins.verify_review(manager.TRAJECTORY_CODE_REVIEW, induction=True)
        with self.assertRaises(ValueError):
            pins.verify_review(prior, witness=True, induction=True)
        prior = manager.WITNESS_CODE_REVIEW
        pins.verify_review(prior, witness=True)
        for key, value in dict(path=pins.WARD_REVIEW_PATH, reviewer="/root/wrong_reviewer", candidate="c"*40,
                               commit=self.plan["main"], blob_sha="a"*40).items():
            with self.subTest(key=key), patch.object(manager, "WITNESS_CODE_REVIEW", dict(prior, **{key: value})):
                with self.assertRaises(ValueError):
                    manager.spectral_sources_ledger()
                forged = copy.deepcopy(self.after)
                forged["scoring_revision"]["overlap_mass_update"]["previous_implementation_review"][key] = value
                with self.assertRaises(coord.Invalid):
                    coord.validate_spectral_sources_assessment(forged, self.routes)
        with self.assertRaises(ValueError):
            pins.verify_review(manager.INDUCTION_CODE_REVIEW, witness=True)
        with self.assertRaises(ValueError):
            pins.verify_review(prior, mass=True, witness=True)
        prior = manager.MASS_CODE_REVIEW
        pins.verify_review(prior, mass=True)
        for key, value in dict(path=pins.WARD_REVIEW_PATH, reviewer="/root/wrong_reviewer", candidate="c"*40,
                               commit=self.plan["main"], blob_sha="a"*40).items():
            with self.subTest(key=key), patch.object(manager, "MASS_CODE_REVIEW", dict(prior, **{key: value})):
                with self.assertRaises(ValueError):
                    manager.spectral_sources_ledger()
                forged = copy.deepcopy(self.after)
                forged["scoring_revision"]["overlap_mixed_update"]["previous_implementation_review"][key] = value
                with self.assertRaises(coord.Invalid):
                    coord.validate_spectral_sources_assessment(forged, self.routes)
        with self.assertRaises(ValueError):
            pins.verify_review(manager.WITNESS_CODE_REVIEW, mass=True)
        with self.assertRaises(ValueError):
            pins.verify_review(prior, mixed=True, mass=True)
        record = manager.MIXED_CODE_REVIEW
        if record:
            pins.verify_review(record, mixed=True)
            source = read(ROOT / "coordination/project.json")["milestone_source"]
            proof = read(ROOT / "coordination/overlap_mixed_assessment_pin_1_11.json")
            args = (source["commit"], source["assessment_path"], source["assessment_blob"], self.raw)
            pins.verify(proof, *args)
            for i in range(len(proof["trees"])):
                altered = copy.deepcopy(proof)
                altered["trees"][i] = altered["trees"][i][4:]
                with self.assertRaises(ValueError):
                    pins.verify(altered, *args)
        else:
            record = dict(prior, candidate=self.mixed["main"], path=pins.MIXED_REVIEW_PATH,
                          reviewer="/root/heat_audit")
        with self.assertRaises(ValueError):
            pins.verify_review(prior, mixed=True)
        with self.assertRaises(ValueError):
            pins.verify_review(prior, spectral=True, mixed=True)
        with self.assertRaises(ValueError):
            pins.verify_review(prior, spectral=True, ward=True)
        for key, value in dict(path=prior["path"], reviewer="/root/wrong_reviewer", candidate="c"*40,
                               commit=self.plan["main"], blob_sha="a"*40).items():
            with self.subTest(key=key), patch.object(manager, "MIXED_CODE_REVIEW", dict(record, **{key: value})):
                forged = manager.spectral_sources_ledger()
                self.assertTrue(manager.validate(forged))
                with self.assertRaises(coord.Invalid):
                    coord.validate_spectral_sources_assessment(manager.assess(forged), self.routes)

    def test_publication(self):
        project, snapshot, tasks, raw = coord.read_inputs(ROOT)
        source = project["milestone_source"]
        if manager.MIXED_CODE_REVIEW is None:
            self.assertEqual(self.after["assessment_state"], "proposed")
            self.assertEqual(snapshot, self.seventh)
            with self.assertRaises(coord.Invalid):
                coord.validate(project, snapshot, tasks, raw, published=True)
        else:
            self.assertEqual(self.after["assessment_state"], "reviewed")
            self.assertEqual(raw, self.raw)
            coord.validate(project, snapshot, tasks, raw, published=True)
            for key, value in [("commit", self.mixed["main"]), ("proof_commit", source["commit"])]:
                changed = copy.deepcopy(project)
                changed["milestone_source"][key] = value
                with self.assertRaises(coord.Invalid):
                    coord.validate(changed, snapshot, tasks, raw, published=True)
        source.update(pending_pins=["commit", "pull_request"], commit=coord.PLACEHOLDER_COMMIT,
                      pull_request=0, assessment_blob=manager.git_blob(self.raw),
                      proof_commit=self.mixed["main"], assessed_main=self.mixed["main"])
        coord.validate(project, self.after, tasks, self.raw)
        report = coord.render(project, self.after, tasks)
        for snippet in ("spectral_sources_1_11.md", "spectral_sources_scope_1_11.md", "103 atomic gates",
                        "C14.1, D01.1, D04.1, D06.1, D07.1, D10.1", "72.7/100", "77.9/100", "overlap_folded_scope_dec24.md",
                        "overlap_full_activities_scope_dec24.md", "overlap_occupied_scope_dec24.md",
                        "overlap_division_scope_dec25.md", "overlap_spectrum_scope_dec25.md",
                        "overlap_charged_scope_dec25.md",
                        "overlap_mixed_scope_dec25.md",
                        "D10.1, C14.1, C15, C16, C17, D05, B08.5, D02.2",
                        "Prior credit with empty references"):
            self.assertIn(snippet, report)
        with self.assertRaises(coord.Invalid):
            coord.validate(project, self.after, tasks, self.raw, published=True)
        altered = self.raw + b" "
        source["assessment_blob"] = manager.git_blob(altered)
        with self.assertRaises(coord.Invalid):
            coord.validate(project, self.after, tasks, altered)


if __name__ == "__main__":
    unittest.main(verbosity=2)
