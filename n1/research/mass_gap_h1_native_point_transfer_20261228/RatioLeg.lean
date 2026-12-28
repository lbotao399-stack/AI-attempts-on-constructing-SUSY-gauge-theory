import D4Bridge.RatioTime
import XuGap.SliceTurn

/-! Boost the actual input band, with its cutoff independent of the rapidity. The high band can be any one containing its image. -/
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
def ratioLeg (L : ℝ) : H →L[ℂ] H :=
  (A.motion P.g).W.toContinuousLinearEquiv.toContinuousLinearMap * S.cut L

theorem ratioLeg_le (L : ℝ) (v : H) : ‖ratioLeg P L v‖ ≤ ‖v‖ := by
  change ‖(A.motion P.g).W (S.cut L v)‖ ≤ _
  rw [(A.motion P.g).W.norm_map]
  exact (S.cut_band L).apply v

theorem ratioLeg_move (L : ℝ) (z : Momentum) (v : H) :
    S.move (A.position P.g z) (ratioLeg P L v) = ratioLeg P L (S.move z v) := by
  change S.U _ ((A.motion P.g).W (S.cut L v)) = (A.motion P.g).W (S.cut L (S.move z v))
  rw [A.covariant]
  exact congrArg (A.motion P.g).W (DFunLike.congr_fun (S.U_cut _ _).eq v)

variable [CompleteSpace H]

def ratioDown (L : ℝ) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℂ _ (ContinuousLinearMap.adjoint (ratioLeg P L)) (ratioLeg P L)

theorem ratioDown_pair (L : ℝ) (T : H →L[ℂ] H) (u v : H) :
    ⟪u,ratioDown P L T v⟫_ℂ = ⟪ratioLeg P L u,T (ratioLeg P L v)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem ratio_slide (L : ℝ) (z : Momentum) (T : H →L[ℂ] H) :
    ratioDown P L (S.transport (A.position P.g z) T) = S.transport z (ratioDown P L T) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ratioDown_pair,S.transport_apply,S.transport_apply]
  simp only [ContinuousLinearMap.mul_apply]
  rw [← neg_neg (A.position P.g z),← S.move_inner,← neg_neg z,← S.move_inner]
  simp only [neg_neg,← map_neg,ratioLeg_move,ratioDown_pair]

theorem ratio_recover {D Y : ℝ → H →L[ℂ] H} {z : ℂ} (hz : z ≠ 0)
    (ht : 0 < τ) (hu : τ ≤ 1) (he : 0 < E) (hb : 0 < b)
    (hi : (E*e)/τ ≤ b*e) (t : SliceTurn A P.g e z D Y) :
    compressed (S.cut (E*e)) (D E) = z⁻¹ • ratioDown P (E*e) (Y b) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,ratioDown_pair]
  have h := t he hb (FiniteLeg.cut S e E u) (FiniteLeg.cut S e E v)
    (ratio_band_input P ht hu (mul_pos hb e.property.1).le hi u)
    (ratio_band_input P ht hu (mul_pos hb e.property.1).le hi v)
  unfold compressed
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← (S.cut_band _).hermitian]
  exact ((congrArg (z⁻¹ * ·) h).trans (inv_mul_cancel_left₀ hz _)).symm

#print axioms XuGap.NativeSchwartz.ratioLeg
#print axioms XuGap.NativeSchwartz.ratioLeg_le
#print axioms XuGap.NativeSchwartz.ratioLeg_move
#print axioms XuGap.NativeSchwartz.ratioDown
#print axioms XuGap.NativeSchwartz.ratioDown_pair
#print axioms XuGap.NativeSchwartz.ratio_slide
#print axioms XuGap.NativeSchwartz.ratio_recover
end XuGap.NativeSchwartz
