-- SPDX-License-Identifier: Apache-2.0
-- Adapted from WilsonBridge.lean and HierarchyBridge.lean at October revision 3456e5e.
import HierarchyBridge

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills YM YM.Lattice YM.Spec YM.OPE.Orbits MeasureTheory Filter
open scoped Topology BigOperators Matrix.Norms.Frobenius
variable {g : GaugeGroup}

/-- The ordered four matrix factors of the public plaquette are the transport
    on the original positive square, including the two reverse edges. -/
theorem square_transport {l : ℕ+} (U : YangMills.Configuration g l) (p : YangMills.Site l × Directions) :
    faceValue U p = plaquette U p.1 p.2.val.1 p.2.val.2 := by
  simp only [faceValue, square, travel, Step.pos_read, Step.neg_read, Step.vec_neg,
    Step.vec_pos, mul_one, plaquette, step]
  congr 4 <;> abel_nf

theorem finite_wilson_energy {l : ℕ+} (U : YangMills.Configuration g l) :
    wilsonEnergy U = YM.Wilson.energy (G := g.core) U := by
  apply Finset.sum_congr rfl
  intro p _
  exact (congrArg g.core.price (square_transport U p)).symm

theorem finite_wilson_law (l : ℕ+) (β : ℝ) :
    wilsonLaw g l β g.core.probHaar = YM.Wilson.law g.core l β := by
  simp only [wilsonLaw, finite_wilson_energy]
  rfl

variable (C : YM.Family g.core)
theorem finite_wilson_moment (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token)
    (x : Fin n → YM.Lattice.Site (C.side N p)) :
    (wilsonFamily C).finiteMoment N p v x = C.numeric N p v x := by
  unfold WilsonFamily.finiteMoment
  change (∫ U, _ ∂wilsonLaw g _ _ g.core.probHaar) = _
  rw [finite_wilson_law, C.num]
  rfl

theorem finite_wilson_smear (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token) (t : YM.Test n) :
    (wilsonFamily C).smear N p v t = YM.Extraction.Order.smears C N p v t := by
  simp only [WilsonFamily.smear, Extraction.Order.smears, finite_wilson_moment]
  rfl

theorem ordered_wilson_limit {S : Table C.book} {s : Extraction.Sequence}
    (ordered : (Extraction.Order.mk .full s).Ordered C S) :
    (wilsonFamily C).Converges s (fun v x => S.read x v) := by
  intro n v t
  simp_rw [finite_wilson_smear]
  exact ordered.reads n v t

theorem projected_wilson_limit {p : Extraction.Order} {S : Table C.book}
    (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    {s : Extraction.Sequence} (ordered : (Extraction.Order.mk .full s).Ordered C S) :
    (wilsonFamily C).Converges s
      (fun v => (hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v)) := by
  intro n v t
  change Fin n → C.book.Token at v
  obtain ⟨good,row,mesh,vol⟩ := ordered_wilson_limit C ordered n v t
  refine ⟨good,row,mesh,?_⟩
  have equality : (∫ x, t x * S.read x v) = ∫ x, t x * S.useAt S x (S.classTokens ∘ v) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change t x * S.read x v = t x * S.useAt S x (S.classTokens ∘ v)
    by_cases sep : x ∈ conf n
    · rw [S.at_project S F.room.kernel.laws.toSymmetric (fun _ => le_rfl) sep]
    · have zero : t x = 0 := YM.Test.vanishes t sep
      simp [zero]
  exact equality ▸ vol

end OctoberRecovery
#print axioms OctoberRecovery.square_transport
#print axioms OctoberRecovery.finite_wilson_energy
#print axioms OctoberRecovery.finite_wilson_law
#print axioms OctoberRecovery.finite_wilson_moment
#print axioms OctoberRecovery.finite_wilson_smear
#print axioms OctoberRecovery.ordered_wilson_limit
#print axioms OctoberRecovery.projected_wilson_limit
