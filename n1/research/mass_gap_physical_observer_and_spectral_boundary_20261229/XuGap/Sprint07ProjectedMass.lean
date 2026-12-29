import XuGap.Sprint07RegularEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A finite-window bound for observer duals. In the estimate of the ultraviolet
tail we credit both the mass already used for reproducing the low input and
the flat part of the intermediate band. The bound is direction-wise.
-/

noncomputable section
namespace XuGap.Sprint07
open LinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (b : OrthonormalBasis ι 𝕜 E) (e : ι → ℝ) (τ μ ρ : ℝ)

/-- Squared row mass forced by the low interpolation equations. -/
def credit (w : EuclideanSpace 𝕜 ι) : ℝ :=
  ∑ i, (loss e τ i)^2 * ‖w i‖^2

/-- Only the excess above a flat high-band price. No charge at ρ. -/
def window (z : E) : ℝ :=
  ∑ i, if μ < e i ∧ e i < ρ then
    (ρ - e i) * (‖b.repr z i‖^2 / (e i - τ)) else 0

/-- Exact credit in the low and intermediate bands, inequality only on
the far band. In particular, the buffer can be chosen equal to τ. -/
theorem mass_window (hτ : τ ≤ μ) (w : EuclideanSpace 𝕜 ι) (z : E)
    (hz : Matches b e τ μ w z) :
    (ρ - τ) * mass b e τ μ z + credit e τ w ≤ ‖z‖^2 + window b e τ μ ρ z := by
  rw [mass, Finset.mul_sum, credit, ← Finset.sum_add_distrib, ← parseval b z,
    window, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : μ < e i
  · have hp := sub_pos.mpr (hτ.trans_lt hi)
    rw [if_pos hi, loss, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (hτ.trans hi.le)),
      zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
    by_cases hu : e i < ρ
    · rw [if_pos ⟨hi, hu⟩]
      apply le_of_eq
      field_simp
      ring
    · rw [if_neg (fun h => hu h.2), add_zero, ← mul_div_assoc]
      exact (div_le_iff₀ hp).mpr (by
        rw [mul_comm (‖b.repr z i‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right (le_of_not_gt hu) _) (sq_nonneg _))
  · rw [if_neg hi, if_neg (fun h => hi h.1), hz i (le_of_not_gt hi),
      norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs, mul_zero, zero_add, add_zero]

/-- Sufficient test with a cap on the original projected dual row.
The cap can instead be any upper bound on the full row before projection. -/
theorem mass_of_window (hτ : τ ≤ μ) (hρ : τ < ρ) (w : EuclideanSpace 𝕜 ι) (z : E)
    (hz : Matches b e τ μ w z) (cap : ℝ) (hc : ‖z‖^2 ≤ cap)
    (hp : cap + window b e τ μ ρ z ≤ (ρ - τ) * ‖w‖^2 + credit e τ w) :
    mass b e τ μ z ≤ ‖w‖^2 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hρ)
  exact le_of_add_le_add_right ((mass_window b e τ μ ρ hτ w z hz).trans
    ((add_le_add_right hc _).trans hp))

/-- The cost on a single strictly high eigenmode alone forces a lower
bound on the total mass, including for gaps arbitrarily close to zero. -/
theorem single_mode (hτ : τ ≤ μ) (z : E) (i : ι) (hi : μ < e i) :
    ‖b.repr z i‖^2 ≤ mass b e τ μ z * (e i - τ) := by
  apply (div_le_iff₀ (sub_pos.mpr (hτ.trans_lt hi))).mp
  unfold mass
  have hnonneg (j : ι) (_ : j ∈ Finset.univ) :
      0 ≤ if μ < e j then ‖b.repr z j‖^2 / (e j - τ) else 0 := by
    split
    next hj => exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hτ.trans hj.le))
    next => exact le_rfl
  simpa only [if_pos hi] using Finset.single_le_sum hnonneg (Finset.mem_univ i)

/-- A near-threshold cluster test, on all directions at once. -/
theorem shell_mass (hτ : τ ≤ μ) (z : E) (s : Finset ι)
    (hs : ∀ i ∈ s, μ < e i ∧ e i ≤ ρ) (hρ : τ ≤ ρ) :
    ∑ i ∈ s, ‖b.repr z i‖^2 ≤ (ρ - τ) * mass b e τ μ z := by
  unfold mass
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) ?_)
  · apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hl, hu⟩ := hs i hi
    rw [if_pos hl, ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr (hτ.trans_lt hl)), mul_comm]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right hu _) (sq_nonneg _)
  · intro i _ _
    apply mul_nonneg (sub_nonneg.mpr hρ)
    split
    next hi => exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hτ.trans hi.le))
    next => exact le_rfl

end XuGap.Sprint07

#print axioms XuGap.Sprint07.credit
#print axioms XuGap.Sprint07.window
#print axioms XuGap.Sprint07.mass_window
#print axioms XuGap.Sprint07.mass_of_window
#print axioms XuGap.Sprint07.single_mode
#print axioms XuGap.Sprint07.shell_mass
