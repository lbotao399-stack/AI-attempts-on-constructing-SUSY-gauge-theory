-- SPDX-License-Identifier: Apache-2.0
import HeavySeaRows

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators

namespace YM.OctoberReview
variable {g : YangMills.GaugeGroup} (C : YangMills.WilsonFamily g)

/-- In four dimensions the number of site tuples cancels the mesh factor
    exactly, leaving only the fixed physical volume at each insertion. -/
theorem smear_volume (N p n : ℕ) :
    ‖(C.mesh N : ℂ) ^ (4*n)‖ *
        (Fintype.card (Fin n → YangMills.Site (C.period p * C.denominator N)) : ℝ)
      = ((C.period p).val : ℝ) ^ (4*n) := by
  have hd : (0 : ℝ) < ((C.denominator N).val : ℝ) := by
    exact_mod_cast (C.denominator N).property
  have cardSite (l : ℕ+) : Fintype.card (YangMills.Site l) = l.val ^ 4 := by
    change Fintype.card (Fin 4 → ZMod l.val) = _
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [Fintype.card_fun, Fintype.card_fin, cardSite]
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, YangMills.WilsonFamily.mesh,
    abs_inv, abs_of_pos hd, PNat.mul_coe, Nat.cast_pow, Nat.cast_mul]
  rw [← pow_mul, ← mul_pow]
  field_simp

/-- Pointwise comparison of every tuple gives a quantitative bound on the
    actual submitted smear, uniformly in the number of fine sites. -/
theorem smear_error
    (w : (N p : ℕ) → YangMills.Configuration g (C.period p * C.denominator N) → ℝ)
    (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (t : YangMills.WilsonFamily.SeparatedTest n) {B ε : ℝ}
    (hB : 0 ≤ B) (ht : ∀ y, ‖t y‖ ≤ B)
    (hε : ∀ x, ‖reweightedMoment C w N p v x - C.finiteMoment N p v x‖ ≤ ε) :
    ‖reweightedSmear C w N p v t - C.smear N p v t‖
      ≤ ((C.period p).val : ℝ) ^ (4*n) * (B*ε) := by
  classical
  rw [reweightedSmear, YangMills.WilsonFamily.smear, ← mul_sub, ← Finset.sum_sub_distrib,
    norm_mul, ← smear_volume C N p n, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x : Fin n → YangMills.Site (C.period p * C.denominator N), (B*ε) := by
      apply Finset.sum_le_sum
      intro x _
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (ht _) (hε x) (norm_nonneg _) hB
    _ = _ := by simp

/-- The quantitative comparison is sufficient on each fixed physical box.
    Its error rate may depend on the labels and the box. -/
theorem smear_tendsto_of_moment_error
    (w : (N p : ℕ) → YangMills.Configuration g (C.period p * C.denominator N) → ℝ)
    (p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (t : YangMills.WilsonFamily.SeparatedTest n) {B : ℝ}
    (hB : 0 ≤ B) (ht : ∀ y, ‖t y‖ ≤ B) (ε : ℕ → ℝ)
    (hlim : Tendsto ε atTop (𝓝 0))
    (hε : ∀ᶠ N in atTop, ∀ x,
      ‖reweightedMoment C w N p v x - C.finiteMoment N p v x‖ ≤ ε N) :
    Tendsto (fun N => reweightedSmear C w N p v t - C.smear N p v t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hε.mono fun N h => smear_error C w N p v t hB ht h)
  simpa using (tendsto_const_nhds (x := ((C.period p).val : ℝ) ^ (4*n))).mul
    ((tendsto_const_nhds (x := B)).mul hlim)

end YM.OctoberReview
#print axioms YM.OctoberReview.smear_volume
#print axioms YM.OctoberReview.smear_error
#print axioms YM.OctoberReview.smear_tendsto_of_moment_error
