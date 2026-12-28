import D4Bridge.RatioInsert

/-! Use the transfer orbit to insert the box on the physical band. The time-smoothed matrix element is evaluated on the input of the same boosted field. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {A : LorentzAction S Λ} {τ L d E b s R : ℝ} {e : GapScale}
    (P : AdaptedBoost A τ)
    {D Y : ℝ → H →L[ℂ] H} {z : ℂ}
variable [CompleteSpace H]
theorem ratio_shell (hz : z ≠ 0) (ht : 0 < τ) (hu : τ ≤ 1)
    (he : 0 < E) (hb : 0 < b) (hi : (E*e)/τ ≤ b*e)
    (t : SliceTurn A P.g e z D Y) (cy : CoherentSlice S e Y)
    (hR : 0 < R) {f : 𝓢(Momentum,ℂ)} (hs : ∀ k, f k ≠ 0 → ‖k‖ ≤ R)
    (w : ContDiffBump (0:ℝ)) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v : H, ‖∫ y, boxKernel spatialKernel (boostWidths τ (R*(τ*e))) 0 y •
        S.transport (spaceVector y)
          (timeAverage w (actualTimeBand S (b*e) ((e:ℝ)⁻¹ • axis 0)) (Y b))
          (S.read (actualTransverseCropSymbol (b*e) (mul_pos hb e.property.1).le
            (-(E*e)) (E*e) (-(E*e)) (E*e)) v)‖ ≤ K*‖v‖) :
    ‖timeAverage w (actualTimeBand S (E*e) (ratioTime P e))
      (shellRead f (τ*e) (S.moving (D E) (E*e) 1))‖ ≤ shellCost f * (‖z⁻¹‖ * K) := by
  let U := timeAverage w (actualTimeBand S (b*e) ((e:ℝ)⁻¹ • axis 0)) (Y b)
  let T := timeAverage w (actualTimeBand S (E*e) (ratioTime P e))
  let Q := S.moving (D E) (E*e) 1
  have hd := (mul_pos he e.property.1).le
  obtain ⟨grid⟩ := S.transfers (D E) hd (r:=(1:ℝ)) zero_le_one
  have hq : RegularBand Q := S.moving_regular (D E) hd 1
  have rel (x y) : T (Q (x+P.pull y)) =
      S.transport x (z⁻¹ • ratioDown P (E*e) (S.transport (spaceVector y) U)) :=
    ratio_averaged P hz ht hu he hb hi t cy x y w
  exact ratio_insert P ht hu (mul_pos ht e.property.1) (mul_pos hb e.property.1).le hi
    hR hs Q hq (P.orbit grid) T U z⁻¹ rel hK h

#print axioms XuGap.NativeSchwartz.ratio_shell
end XuGap.NativeSchwartz
