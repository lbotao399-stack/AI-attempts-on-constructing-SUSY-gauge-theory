import D4Bridge.RingSum

/-! The rescaled spectral action on the original compression. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)

def cutOrbit (n i : ℕ) (x : Momentum) :=
  S.moving (D n n i) (e i*n) (e i)⁻¹ x

variable (he : ∀ i, 0 < e i)

omit [CompleteSpace H] in
theorem measured_orbit (f : SpaceTest) (n i : ℕ) :
    (∫ x, f x • cutOrbit S e D n i x) = sample S e D f n n i := by
  simp only [sample,wave,cutOrbit,JointSpectrum.moving_eq,smul_neg,neg_smul]
  rfl

omit [CompleteSpace H] in
include he in
theorem cut_transfer (n i : ℕ) : Nonempty (TransferBand (n:ℝ) (cutOrbit S e D n i)) := by
  have h := S.transfers (D n n i) (mul_nonneg (he i).le (Nat.cast_nonneg n))
    (inv_nonneg.mpr (he i).le)
  rwa [inv_mul_cancel_left₀ (he i).ne'] at h

omit [CompleteSpace H] in
include he in
theorem cut_regular (n i : ℕ) : RegularBand (cutOrbit S e D n i) :=
  S.moving_regular _ (mul_nonneg (he i).le (Nat.cast_nonneg n)) _

include he in
theorem sample_linear {F : Filter ℕ} (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (b : RingBounds F (cutOrbit S e D n) (C*(1+(n:ℝ))))
    (z : CenterSmall F (cutOrbit S e D n)) (f : SpaceTest) :
    ∀ᶠ i in F, ‖sample S e D f n n i‖ ≤
      2*((∫ x, ‖f x‖)*C + sixMass f*C + 1)*(1+(n:ℝ)) := by
  simpa only [measured_orbit] using
    linear_sum (fun i => (cut_transfer S e D he n i).some) (cut_regular S e D he n)
      hC (Nat.cast_nonneg n) b z f

#print axioms XuGap.NativeSchwartz.cutOrbit
#print axioms XuGap.NativeSchwartz.measured_orbit
#print axioms XuGap.NativeSchwartz.cut_transfer
#print axioms XuGap.NativeSchwartz.cut_regular
#print axioms XuGap.NativeSchwartz.sample_linear
end XuGap.NativeSchwartz
