import MassLift.Jets
import MassLift.Cycle
import MassLift.Free

/-! No free equation through weight seven after gauge invariance and the classical quotient. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff
open Module

theorem jet_four (Φ : Smooth) {P : Raw} (hp : P ∈ rawDim 7) :
    (firstJet Φ).value (four P) = Φ.value (four P) := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hi hj => simp only [map_add, hi, hj]
  | smul _ _ _ hi => simp only [map_smul, hi]
  | mem p hp =>
    obtain ⟨w, hw, hn, rfl⟩ := hp
    match w, hw, hn with
    | [(x, a)], _, _ => rw [four_singleton, map_zero, map_zero]
    | (x, a) :: (y, b) :: l, _, hn =>
      have hx := x.three_le
      have hy := y.three_le
      simp only [wordWeight, List.map_cons, List.sum_cons] at hn
      have he : l = [] := by
        cases l with
        | nil => rfl
        | cons z l =>
          have hz := z.1.three_le
          simp only [List.map_cons,List.sum_cons] at hn
          omega
      rw [he,equal_color]
      split
      · simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one,map_smul,map_mul,jet_letter Φ x (by omega),jet_letter Φ y (by omega)]
      · rw [map_zero,map_zero]

theorem jet_seven (Φ : Smooth) {P : Raw} (hp : P ∈ polyDim 7) :
    (firstJet Φ).value P = Φ.value P := by
  have e := jet_four Φ hp.1
  rw [four_invariant hp,map_smul,map_smul] at e
  exact (smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0)) e

theorem no_free_seven : freeNull ⊓ Label.dim 7 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 ?_
  intro V h
  obtain ⟨P,hp,he⟩ := (show V.val ∈ labelsUpTo 7 from h.2)
  have hz : P ∈ classicalZero := by
    refine (Submodule.mem_iInf _).2 fun Φ => ?_
    have h0 : (firstJet Φ).eval V.val = 0 :=
      (Submodule.mem_iInf _).1 h.1 ⟨firstJet Φ,jet_free Φ⟩
    rw [← he, Smooth.eval, Submodule.mkQ_apply, Submodule.liftQ_apply] at h0
    change Φ.value P = 0
    rw [← jet_seven Φ hp]
    exact h0
  have hq : classicalZero.mkQ P = 0 := by
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Subtype.ext (he.symm.trans hq)

theorem free_rank_seven (K : Submodule ℂ Label) {n : ℕ} (hn : n ≤ 7) :
    finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ ↥(K ⊓ Label.dim n) := by
  have h : freeNull ⊓ Label.dim n = ⊥ :=
    le_bot_iff.1 ((inf_le_inf_left _ (labelDim_mono hn)).trans no_free_seven.le)
  rw [h,finrank_bot]
  exact Nat.zero_le _

#print axioms MassLift.jet_four
#print axioms MassLift.jet_seven
#print axioms MassLift.no_free_seven
#print axioms MassLift.free_rank_seven

end MassLift
end
