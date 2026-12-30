import XuGap.SharpSeaLegs
import XuGap.SharpSeaTelescope
import XuGap.SharpSeaReceipt

/-!
# Independent height coordinates on a common measured history

A mask can depend on the whole tuple. The variation is computed
before summing any heights, matching signs or histories.
-/

noncomputable section
open MeasureTheory XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.Measured.Sea XuGap.Measured.Window XuGap.OriginalMeasure
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] {I Ω J : Type} [MeasurableSpace Ω]
    [Fintype J] [DecidableEq J]
    (S : Experiment n I Ω) (p : J → I × I) (w : Ω → (J → ℝ) → ℂ)

def jointChange (z : Ω) :=
  let D := S.showAt z
  ∑ c ∈ Fintype.piFinset (fun _ : J => D.grid),
    ‖w z c * tensor (fun j => D.actual (p j).1 (p j).2) c -
     w z c * tensor (fun j => D.refLine (p j).1 (p j).2) c‖

theorem joint_nonneg (z : Ω) : 0 ≤ jointChange S p w z :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

variable (T : Ω → Fine n →ₗ[ℂ] Fine n) {R K L : ℝ}
    (hk : 0 ≤ K) (ht : ∀ ω x, ‖T ω x‖ ≤ K * ‖x‖)
    (hl : 0 ≤ L)
include hk ht hl

theorem joint_point (z : Ω) (hz : gaugeDensity S.β (S.D.link z) ≠ 0)
    (hw : ∀ c ∈ Fintype.piFinset (fun _ : J => ((substitute S T).showAt z).grid), ‖w z c‖ ≤ L)
    (hu : ∀ j, len (S.r (p j).1 z) ≤ R) (hv : ∀ j, len (S.r (p j).2 z) ≤ R) :
    jointChange (substitute S T) p w z ≤
      L * ((∑ j, totalChange (substitute S T) (p j).1 (p j).2 z) *
        (S.m⁻¹ * costScale K R) ^ (Fintype.card J - 1)) := by
  let D := (substitute S T).showAt z
  have h (j : J) := leg_caps S T hk ht (p j).1 (p j).2 z hz (hu j) (hv j)
  exact sum_price (fun _ => D.grid) (fun j => D.actual (p j).1 (p j).2)
    (fun j => D.refLine (p j).1 (p j).2) (fun j => (h j).1) (fun j => (h j).2) (w z) hl hw

theorem joint_mean
    (hw : ∀ᵐ z ∂S.μ, ∀ c ∈ Fintype.piFinset
      (fun _ : J => ((substitute S T).showAt z).grid), ‖w z c‖ ≤ L)
    (hu : ∀ i, ∀ᵐ z ∂S.μ, len (S.r i z) ≤ R) (B : J → ℝ)
    (he : ∀ j, Integrable (totalChange (substitute S T) (p j).1 (p j).2) S.μ ∧
      (∫ z, totalChange (substitute S T) (p j).1 (p j).2 z ∂S.μ) ≤ B j) :
    Paid S.μ (jointChange (substitute S T) p w)
      (L*((∑ j, B j) * (S.m⁻¹ * costScale K R) ^ (Fintype.card J - 1))) := by
  have h₁ : ∀ᵐ z ∂S.μ, ∀ j, len (S.r (p j).1 z) ≤ R :=
    ae_all_iff.mpr fun j => hu (p j).1
  have h₂ : ∀ᵐ z ∂S.μ, ∀ j, len (S.r (p j).2 z) ≤ R :=
    ae_all_iff.mpr fun j => hu (p j).2
  refine pay_sum S.μ _ (fun j => totalChange (substitute S T) (p j).1 (p j).2) hl
    (pow_nonneg (mul_nonneg (inv_nonneg.mpr S.pos.le) (costScale_nonneg _ _)) _) B he ?_
  filter_upwards [S.support,hw,h₁,h₂] with z hz hw' hu' hv'
  exact joint_point S p w T hk ht hl z hz hw' hu' hv'

#print axioms XuGap.SharpLow.jointChange
#print axioms XuGap.SharpLow.joint_nonneg
#print axioms XuGap.SharpLow.joint_point
#print axioms XuGap.SharpLow.joint_mean

end XuGap.SharpLow
