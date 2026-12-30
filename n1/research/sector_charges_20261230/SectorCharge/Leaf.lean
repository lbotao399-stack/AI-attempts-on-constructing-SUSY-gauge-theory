import SectorCharge.Sector

/-! # The leaf `SectorCharges`

Outside one null set the relations of the charges hold on the words of a countable family (`rules_ae`). They give the charges of the sector (`chargeLaws`). -/

noncomputable section

open MeasureTheory GoT GoT.Theory LatticeGap LatticeDag.Sectors

namespace SectorCharge

theorem separable_SL2 : ∃ R : Set SL2, R.Countable ∧ Dense R := by
  haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  haveI : SecondCountableTopology SL2 := TopologicalSpace.Subtype.secondCountableTopology {A : Matrix (Fin 2) (Fin 2) ℂ | A.det = 1}
  exact TopologicalSpace.exists_countable_dense SL2

/-- **The leaf.** -/
theorem sectorCharges : SectorCharges := by
  classical
  intro T hL _ o kill C F hF
  obtain ⟨G⟩ := exists_family hL
  obtain ⟨R, cR, dR⟩ := separable_SL2
  let good (a : C.Λ) : Prop := ∃ q qb : Fin 2 → Module.End ℂ (F a).U.smooth, ChargeLaws (recharge (F a) q qb).theory
  refine ⟨fun a => if h : good a then h.choose else 0, fun a => if h : good a then h.choose_spec.choose else 0, ?_⟩
  filter_upwards [hF.fields, hF.relativity, rules_ae o kill hF G cR] with a h1 h2 h3
  have h : good a := chargeLaws h1 h2 h3 dR
  simp only [dif_pos h]
  exact h.choose_spec.choose_spec

end SectorCharge
