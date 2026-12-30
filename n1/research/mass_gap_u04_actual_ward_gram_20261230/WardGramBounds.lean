import XuGap.WardGramPencil
import XuGap.WardGramTwo

/-!
# Physical upper bound and positive-mass inverse bound
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)
attribute [local instance] slot_nonzero

theorem kernel_contract (ha : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) (ht : m ≤ 1) : ‖kernel U m‖ ≤ 1 := by
  rw [pencil]
  have h := two_upper _ _ (first_unit n) (second_unit β U ha)
    (a := (1+m)/2) (b := (1-m)/2) (by linarith) (by linarith)
  exact h.trans (by linarith)

theorem kernel_unit (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 < m) : IsUnit (kernel U m) :=
  (pfaffian_ne_iff _ (slot_even n) (skew_majorana β U m ha)).mp
    (vacuum_nonzero β U m e ha hm)

theorem inverse_bound (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 < m) (ht : m ≤ 1) : ‖(kernel U m)⁻¹‖ ≤ m⁻¹ := by
  have hu := kernel_unit β U m e ha hm
  have h := two_lower _ _ (kernel U m)⁻¹ (first_unit n) (second_unit β U ha)
    (a := (1+m)/2) (b := (1-m)/2) (by linarith) (by linarith)
  rw [← pencil, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    norm_one,show (1+m)/2 - (1-m)/2 = m by ring] at h
  rwa [← one_div m, le_div_iff₀ hm, mul_comm]

#print axioms XuGap.WardGram.kernel_contract
#print axioms XuGap.WardGram.kernel_unit
#print axioms XuGap.WardGram.inverse_bound

end XuGap.WardGram
