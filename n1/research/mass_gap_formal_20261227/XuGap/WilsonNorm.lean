import XuGap.FlatEnergy

/-!
# Global Wilson norm and finite-period energy comparisons

Each directional term minus identity is unitary. Taking the constant
term outside their sum bounds the norm by seven on all link fields.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
namespace XuGap

variable {S : Type*} [Fintype S] [DecidableEq S]

local notation "opS" => (toEuclideanCLM (𝕜 := ℂ) (n := S))

theorem spin_unitary_isometry {U : CBlock S} (hU : U ∈ unitary _)
    (v : SpinSpace S) : ‖opS U v‖ = ‖v‖ := by
  have he := realForm_square v U
  rw [unitary.star_mul_self_of_mem hU, realForm_one] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.symm

theorem unitary_period_grad {U : CBlock S} (hU : U ∈ unitary _)
    (v : SpinSpace S) (k : ℕ) :
    ‖opS (1 - U ^ k) v‖ ≤ (k : ℝ) * ‖opS (1 - U) v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : 1 - U ^ (k+1) = U * (1 - U ^ k) + (1 - U) := by
      rw [pow_succ', mul_sub, mul_one]
      abel
    rw [he, map_add, ContinuousLinearMap.add_apply, map_mul, ContinuousLinearMap.mul_apply,
      Nat.cast_succ, add_mul, one_mul]
    apply (norm_add_le _ _).trans
    rw [spin_unitary_isometry hU]
    exact add_le_add ih le_rfl

theorem realForm_upper (v : SpinSpace S) (A : CBlock S) {e : ℝ} (h : ‖A‖ ≤ e) :
    realForm v A ≤ e * ‖v‖ ^ 2 := by
  have hl := realForm_lower v (-A) (show ‖-A‖ ≤ e by rwa [norm_neg])
  rw [realForm, map_neg, ContinuousLinearMap.neg_apply, inner_neg_right, Complex.neg_re] at hl
  exact neg_le_neg_iff.mp hl

variable (F : SpinTransport S)

theorem SpinTransport.direction_shift (i : Fin 4) : F.direction i - 1 ∈ unitary _ := by
  have hh : star (F.direction i - 1) * (F.direction i - 1) = 1 := by
    rw [star_sub, star_one, sub_mul, mul_sub, mul_one, one_mul, F.direction_product]
    abel
  exact unitary.mem_iff.mpr ⟨hh, mul_eq_one_comm.mp hh⟩

theorem SpinTransport.wilson_norm [Nonempty S] : ‖F.negativeWilson‖ ≤ 7 := by
  have he : F.negativeWilson =
      ((1 : CBlock S) + 1 + 1) + ∑ i, (F.direction i - 1) := by
    rw [SpinTransport.negativeWilson, Fin.sum_univ_four, Fin.sum_univ_four]
    abel
  have hm : ‖(1 : CBlock S) + 1 + 1‖ ≤ 3 := by
    apply (norm_add_le _ _).trans
    linarith [norm_one (α := CBlock S), norm_add_le (1 : CBlock S) 1]
  rw [he]
  apply (norm_add_le _ _).trans
  have hb := norm_sum_le (Finset.univ : Finset (Fin 4)) (fun i => F.direction i - 1)
  have ha (i : Fin 4) : ‖F.direction i - 1‖ = 1 :=
    CStarRing.norm_of_mem_unitary (F.direction_shift i)
  simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one] at hb
  linarith

theorem SpinTransport.modulus_norm [Nonempty S]
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 / 2 ≤ r ^ 2) :
    ‖cfc (abs : ℝ → ℝ) F.kernel‖ ≤ 7 := by
  have he := F.wilson_norm
  rwa [F.polar_factor h, CStarRing.norm_mem_unitary_mul _ (F.polar_unitary h)] at he

end XuGap

#print axioms XuGap.spin_unitary_isometry
#print axioms XuGap.unitary_period_grad
#print axioms XuGap.realForm_upper
#print axioms XuGap.SpinTransport.direction_shift
#print axioms XuGap.SpinTransport.wilson_norm
#print axioms XuGap.SpinTransport.modulus_norm
