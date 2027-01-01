import ExactContacts.MagneticCut
import ExactContacts.MixedChange
import ExactContacts.ChiralVacuum

/-!
# Stability for the empty, single and doubled one-sided determinants
-/

noncomputable section
namespace ExactContacts.Sampling

open scoped Matrix Matrix.L2OpNorm
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap ExactContacts.Marked
variable {n : ℕ} [NeZero n] {k d : ℕ} {β z r : ℝ} {A B : Op n} {U : Config n}

theorem plus_norm (n : ℕ) [NeZero n] : ‖plusBlock n‖ ≤ 1 := by
  rw [plusBlock,norm_smul]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans
  rw [norm_one,LinkVolume.chir_size]
  norm_num

theorem boost_norm (l : Fin k → Slot n) (t : k ≤ 4) (p : 0 ≤ z) (q : z ≤ 1) :
    ‖boosted z l‖ ≤ 5 := by
  rw [boosted,norm_smul,norm_pow,Complex.norm_of_nonneg p]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ p q)).trans
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (plus_norm _)).trans
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (plus_norm _)).trans
  apply (norm_add_le _ _).trans
  rw [norm_one]
  linarith [extra_norm l,show (k:ℝ) ≤ 4 by exact_mod_cast t]

theorem one_norm (w : ‖A‖ ≤ 2) (e : ‖B‖ ≤ 5) : ‖oneSided A B‖ ≤ 17 := by
  apply (norm_add_le _ _).trans
  refine (add_le_add w ((norm_mul_le _ _).trans
    (mul_le_mul e (norm_sub_le _ _) (norm_nonneg _) (by positivity)))).trans ?_
  rw [norm_one]
  linarith

omit [NeZero n] in
theorem one_change {H : Op n} (e : ‖H‖ ≤ 5) (a : ‖B-A‖ ≤ r) :
    ‖oneSided B H - oneSided A H‖ ≤ 6*r := by
  have t : oneSided B H - oneSided A H = (B-A) - H*(B-A) := by
    simp only [oneSided,mul_sub]
    abel
  rw [t]
  apply (norm_sub_le _ _).trans
  apply (add_le_add a ((norm_mul_le _ _).trans
    (mul_le_mul e a (norm_nonneg _) (by positivity)))).trans
  linarith

theorem boost_change (l : Fin k → Slot n) (t : k ≤ 4) (p : 0 ≤ z) (q : z ≤ 1)
    (s : 0 < r) (u : r ≤ 1) (w : ‖A‖ ≤ 1) (a : ‖B-A‖ ≤ r) :
    |boostedVac B z l - boostedVac A z l| ≤
      Real.sqrt ((17:ℝ)^(slotCount n) * (slotCount n * (6*r))) := by
  have b : ‖B‖ ≤ 2 := by linarith [norm_sub_norm_le B A]
  have y := boost_norm l t p q
  have m := det_change (by norm_num) (one_norm (w.trans (by norm_num)) y)
    (one_norm b y) (one_change y a) (by positivity)
  rw [show Fintype.card (Slot n) = slotCount n by rw [slotCount_eq]; simp [Slot,Site]; ring] at m
  exact (sqrt_change (norm_nonneg _) (norm_nonneg _)).trans
    (Real.sqrt_le_sqrt ((abs_norm_sub_norm_le _ _).trans m))

end ExactContacts.Sampling
