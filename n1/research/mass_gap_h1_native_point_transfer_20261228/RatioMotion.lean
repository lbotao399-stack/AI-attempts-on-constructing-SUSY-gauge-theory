import D4Bridge.RatioLeg

/-! Pull back a time translation on the image band. This identity keeps both compressions on the original Hilbert space. -/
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
theorem moving_cut (S : JointSpectrum H) (V : H →L[ℂ] H) (L : ℝ) (x : Momentum) :
    compressed (S.cut L) (S.moving V L 1 x) = S.moving V L 1 x := by
  rw [JointSpectrum.moving,← S.transport_cut]
  congr 1
  simp only [compressed,← mul_assoc,actualTimeBand_cut_idem]
  rw [mul_assoc _ (S.cut L),actualTimeBand_cut_idem]

variable [CompleteSpace H]

theorem ratio_motion (hz : z ≠ 0) (ht : 0 < τ) (hu : τ ≤ 1)
    (he : 0 < E) (hb : 0 < b) (hi : (E*e)/τ ≤ b*e)
    (t : SliceTurn A P.g e z D Y) (cy : CoherentSlice S e Y)
    (x : Momentum) (y : Spatial) (u : ℝ) :
    actualTimeBand S (E*e) (ratioTime P e) u
        (S.moving (D E) (E*e) 1 (x+P.pull y)) =
      S.transport x (z⁻¹ • ratioDown P (E*e) (S.transport (spaceVector y)
        (actualTimeBand S (b*e) ((e:ℝ)⁻¹ • axis 0) u (Y b)))) := by
  have hy : A.position P.g (P.pull y) = spaceVector y := (A.position P.g).apply_symm_apply _
  have hm : A.position P.g (u • ratioTime P e) = u • ((e:ℝ)⁻¹ • axis 0) := by
    rw [map_smul,ratioTime,LinearEquiv.apply_symm_apply]
  rw [actualTimeBand_matches _ _ _ _ _ (moving_cut _ _ _ _),
    actualTimeBand_matches _ _ _ _ _ (cy hb le_rfl),JointSpectrum.moving,one_smul,
    ← S.transport_add,ratio_recover P hz ht hu he hb hi t,map_smul,map_smul,
    show u • ratioTime P e + (x+P.pull y) = x+(P.pull y + u • ratioTime P e) by abel,
    S.transport_add,S.transport_add,← hy,← hm,ratio_slide,ratio_slide]

theorem ratio_averaged (hz : z ≠ 0) (ht : 0 < τ) (hu : τ ≤ 1)
    (he : 0 < E) (hb : 0 < b) (hi : (E*e)/τ ≤ b*e)
    (t : SliceTurn A P.g e z D Y) (cy : CoherentSlice S e Y)
    (x : Momentum) (y : Spatial) (f : ContDiffBump (0:ℝ)) :
    timeAverage f (actualTimeBand S (E*e) (ratioTime P e))
        (S.moving (D E) (E*e) 1 (x+P.pull y)) =
      S.transport x (z⁻¹ • ratioDown P (E*e) (S.transport (spaceVector y)
        (timeAverage f (actualTimeBand S (b*e) ((e:ℝ)⁻¹ • axis 0)) (Y b)))) := by
  have h₁ := actualTimeBand_cont S _ (mul_pos he e.property.1).le (ratioTime P e)
  have h₂ := actualTimeBand_cont S _ (mul_pos hb e.property.1).le ((e:ℝ)⁻¹ • axis 0)
  let T := (S.transport x).comp (z⁻¹ • (ratioDown P (E*e)).comp (S.transport (spaceVector y)))
  change _ = T _
  rw [timeAverage_apply f h₁,timeAverage_apply f h₂,
    ← T.integral_comp_comm (timeAverage_integrable f (h₂.clm_apply (continuous_const (y:=Y b))))]
  apply integral_congr_ae
  filter_upwards with u
  rw [← Complex.coe_smul,← Complex.coe_smul,map_smul,ratio_motion P hz ht hu he hb hi t cy]
  rfl

#print axioms XuGap.NativeSchwartz.moving_cut
#print axioms XuGap.NativeSchwartz.ratio_motion
#print axioms XuGap.NativeSchwartz.ratio_averaged
end XuGap.NativeSchwartz
