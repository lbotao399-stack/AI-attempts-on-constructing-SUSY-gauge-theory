import BoundaryWords.RealDirection

/-! A form arbitrarily close to positive multiples of real differences has zero imaginary part. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {r : ℝ}

theorem real_estimate {M H R : Fin k → Fin k → ℂ} (c : Fin k → ℂ) (a : ℝ)
    (g : Gram H) (h : (quadratic c R).im = 0)
    (b : ∀ i j, ‖M i j - (a:ℂ) * (H i j - R i j)‖ ≤ r) :
    |(quadratic c M).im| ≤ price c * r := by
  obtain ⟨z,_,e⟩ := g c
  have f := form_cost (M:=M) (T:=fun i j => (a:ℂ)*(H i j - R i j)) c b
  rw [subtract_form,e] at f
  have q := (Complex.abs_im_le_norm _).trans f
  simpa only [Complex.sub_im,Complex.mul_im,Complex.ofReal_im,h,sub_zero,
    mul_zero,zero_mul,add_zero] using q

theorem zero_imaginary {z : ℂ} (c : Fin k → ℂ)
    (h : ∀ r : ℝ, 0 < r → |z.im| ≤ price c * r) : z.im = 0 := by
  by_contra e
  have a := abs_pos.mpr e
  have b := price_nonneg c
  have p : 0 < price c + 1 := by linarith
  have q := h _ (div_pos a p)
  rw [← mul_div_assoc,le_div_iff₀ p] at q
  linarith

#print axioms BoundaryWords.real_estimate
#print axioms BoundaryWords.zero_imaginary

end BoundaryWords
end
