import Recon.Proof.VaryAlgebra
import Recon.Proof.MomentumBound
import Recon.Proof.CoreExtend

/-! # The variation is bounded by one power of the energy -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Sectors Recon

namespace Recon.Charge

variable {T : Theory}

theorem vary_en (vm : VaryMom) (d : Module.End ℂ T.L) (k : ℕ) (X : Combo T) : vary d (en k X) = en k (vary d X) := by
  induction k generalizing X with
  | zero => simp [en]
  | succ k ih =>
    have e (Y : Combo T) : en (k + 1) Y = en k (Y + mom 0 Y) := by simp only [en, pow_succ]; rfl
    rw [e, e, ih, map_add, vm]

theorem vec_en' (m : VecMom) (hF : Fields T) (k : ℕ) (X : Combo T) : vec (whole T) (en k X) = T.U.energy k (vec (whole T) X) := by
  induction k generalizing X with
  | zero => simp [en, PoincareRep.energy]
  | succ k ih =>
    rw [show en (k + 1) X = en k (X + mom 0 X) by simp only [en, pow_succ]; rfl, ih, map_add, m T hF, StCore.energy_succ, StCore.energy_one]

/-- `‖q X‖² + ‖q̄ X‖² = -⟪X, {q, q̄} X⟫ ≤ C² ‖(1 + H) X‖²`. -/
theorem square_bound (adj : VaryAdjoint) (alg : VaryAlgebra) (mb : MomentumBound) (v : Vars T) (α : Fin 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X ∈ cpt T, ‖(vec (whole T) (vary (T.δ α) X) : T.H)‖ ^ 2 + ‖(vec (whole T) (vary (T.δb α) X) : T.H)‖ ^ 2 ≤
      B * ‖(T.U.energy 1 (vec (whole T) X) : T.H)‖ ^ 2 := by
  obtain ⟨c, hc⟩ := alg T v α α
  refine ⟨∑ μ, ‖c μ‖, by positivity, fun X hX => ?_⟩
  have a1 := adj T v α _ (vary_cpt (T.δ α) hX) X hX
  have a2 := congrArg conj (adj T v α X hX _ (vary_cpt (T.δb α) hX))
  rw [map_neg, inner_conj_symm, inner_conj_symm] at a2
  have s := congrArg (fun w : T.U.smooth => ⟪(vec (whole T) X : T.H), (w : T.H)⟫_ℂ) (hc X)
  simp only [map_add, Submodule.coe_add, inner_add_right] at s
  have a3 : ⟪(vec (whole T) X : T.H), (vec (whole T) (vary (T.δ α) (vary (T.δb α) X)) : T.H)⟫_ℂ =
      -⟪(vec (whole T) (vary (T.δb α) X) : T.H), (vec (whole T) (vary (T.δb α) X) : T.H)⟫_ℂ := by rw [a2, neg_neg]
  rw [a1, a3, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at s
  have n := congrArg norm s
  have e1 : ‖(vec (whole T) X : T.H)‖ ≤ ‖(T.U.energy 1 (vec (whole T) X) : T.H)‖ := by
    simpa [PoincareRep.energy] using energy_mono v.rel.spectrum zero_le_one (vec (whole T) X)
  have r : ‖⟪(vec (whole T) X : T.H), ((∑ μ, c μ • T.U.P μ (vec (whole T) X) : T.U.smooth) : T.H)⟫_ℂ‖ ≤
      (∑ μ, ‖c μ‖) * ‖(T.U.energy 1 (vec (whole T) X) : T.H)‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    have : ‖((∑ μ, c μ • T.U.P μ (vec (whole T) X) : T.U.smooth) : T.H)‖ ≤ (∑ μ, ‖c μ‖) * ‖(T.U.energy 1 (vec (whole T) X) : T.H)‖ := by
      rw [Submodule.coe_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
      rw [Submodule.coe_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (mb T.H T.U v.rel.spectrum μ _) (norm_nonneg _)
    calc _ ≤ _ := mul_le_mul e1 this (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  refine le_trans (le_of_eq ?_) (n ▸ r)
  rw [← neg_add, norm_neg, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_add, RCLike.norm_ofReal, abs_of_nonneg (by positivity), add_comm]

/-- **N6 from N2, N3, N4, N5 and `MomentumBound`.** -/
theorem varyBound_of (adj : VaryAdjoint) (alg : VaryAlgebra) (vm : VaryMom) (m : VecMom) (mb : MomentumBound) : VaryBound := by
  intro T v α
  obtain ⟨B, B0, b⟩ := square_bound adj alg mb v α
  refine ⟨√B, Real.sqrt_nonneg _, fun k X hX => ?_⟩
  have h := b _ (en_cpt k hX)
  have e : T.U.energy 1 (T.U.energy k (vec (whole T) X)) = T.U.energy (k + 1) (vec (whole T) X) := by
    simp only [PoincareRep.energy, ← Module.End.mul_apply, ← pow_add, add_comm]
  rw [vary_en vm, vary_en vm, vec_en' m v.fields, vec_en' m v.fields, vec_en' m v.fields, e] at h
  have q : (√B * ‖(T.U.energy (k + 1) (vec (whole T) X) : T.H)‖) ^ 2 = B * ‖(T.U.energy (k + 1) (vec (whole T) X) : T.H)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt B0]
  constructor <;> refine le_of_sq_le_sq ?_ (by positivity) <;> rw [q]
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans h

theorem varyBound : VaryBound := varyBound_of (varyAdjoint_of starLaws) varyAlgebra varyMom vecMom Fib.momentumBound

end Recon.Charge

#print axioms Recon.Charge.varyBound_of
#print axioms Recon.Charge.varyBound
