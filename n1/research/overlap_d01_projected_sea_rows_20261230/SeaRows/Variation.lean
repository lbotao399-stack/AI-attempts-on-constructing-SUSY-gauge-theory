import SeaRows.Rows
import SeaRows.Weights

/-! Sums are taken over distinct heights before the gauge average. Neither bound contains a rank factor. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

def variation (U : Config n) (A : Op n) (f g : Row n) : ℝ :=
  ∑ c ∈ spectrumRows U, ‖piece U A f g c‖

theorem variation_nonneg (U : Config n) (A : Op n) (f g : Row n) :
    0 ≤ variation U A f g := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem dual_price {A : Op n} (ha : Commute (inverseEnergy U) A) (f g : Row n) :
    variation U A f g ≤ ‖act (star A) (dual f)‖ * ‖col g‖ := by
  let x := act (star A) (dual f)
  let y := mate g
  let l := fun c => ‖act (heightProjection U c) x‖
  let r := fun c => ‖act (heightProjection U c) y‖
  calc
    _ ≤ ∑ c ∈ spectrumRows U, l c * r c := by
      apply Finset.sum_le_sum
      intro c _
      rw [block_pull ha]
      exact norm_inner_le_norm _ _
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt _ l r).trans (by
      dsimp only [l,r]
      rw [parseval,parseval,Real.sqrt_sq (norm_nonneg x),Real.sqrt_sq (norm_nonneg y)]
      exact (congrArg (fun t => ‖x‖ * t) (mate_norm g)).le)

theorem unit_price (U : Config n) (f g : Row n) :
    variation U 1 f g ≤ ‖col f‖ * ‖col g‖ := by
  simpa only [star_one,apply_one,dual_norm] using dual_price (U:=U) (Commute.one_right _) f g

theorem weighted_sum {A : Op n} (ha : Commute (inverseEnergy U) A)
    (hb : BlockBound U m A) (f g : Row n) (w : ℝ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ c ∈ spectrumRows U, ‖w c‖ ≤ B * radius m c) :
    ∑ c ∈ spectrumRows U, ‖w c * piece U A f g c‖ ≤ B * (‖col f‖ * ‖col g‖) := by
  let x := dual f
  let y := mate g
  let l := fun c => ‖act (heightProjection U c) x‖
  let r := fun c => ‖act (heightProjection U c) y‖
  calc
    _ ≤ B * ∑ c ∈ spectrumRows U, l c * r c := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c hc
      rw [norm_mul,block_line ha]
      let a := act (star A) (act (heightProjection U c) x)
      have h₁ : ‖w c‖ * ‖a‖ ≤ B * l c := by
        calc
          _ ≤ B * radius m c * ‖a‖ := mul_le_mul_of_nonneg_right (hw c hc) (norm_nonneg _)
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb c x) hB
      exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)).trans
        (by rw [← mul_assoc,← mul_assoc B]; exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply (Real.sum_mul_le_sqrt_mul_sqrt _ l r).trans
      dsimp only [l,r]
      rw [parseval,parseval,Real.sqrt_sq (norm_nonneg x),Real.sqrt_sq (norm_nonneg y),
        show ‖x‖ = ‖col f‖ from dual_norm _,show ‖y‖ = ‖col g‖ from mate_norm _]

include h in
theorem unweighted_sum {A : Op n} (ha : Commute (inverseEnergy U) A)
    (hb : BlockBound U m A) (f g : Row n) :
    variation U A f g ≤ (‖col f‖ * ‖col g‖) / m := by
  have g₁ : ∀ c ∈ spectrumRows U, ‖(1:ℂ)‖ ≤ m⁻¹ * radius m c := by
    intro c _
    rw [norm_one,inv_mul_eq_div,one_le_div h.2.1]
    exact radius_lower h.2.1 h.2.2 _
  simpa only [one_mul,inv_mul_eq_div] using
    weighted_sum ha hb f g (fun _ => 1) (inv_nonneg.mpr h.2.1.le) g₁

#print axioms XuGap.SeaRows.variation
#print axioms XuGap.SeaRows.variation_nonneg
#print axioms XuGap.SeaRows.dual_price
#print axioms XuGap.SeaRows.unit_price
#print axioms XuGap.SeaRows.weighted_sum
#print axioms XuGap.SeaRows.unweighted_sum

end XuGap.SeaRows
