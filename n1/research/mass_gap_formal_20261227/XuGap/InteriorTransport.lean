import XuGap.InteriorPolynomial
import XuGap.PhysicalBand
import XuGap.RootRemoval

/-!
# Translation on both full input bands, with an interior vacuum estimate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem JointSpectrum.interiorCut_move (E : ℝ) (x : Momentum) :
    Commute (S.interiorCut E) (S.move x) := by
  change S.read (interiorIndicator E) * S.read (translationWave (splitPosition x)) =
    S.read (translationWave (splitPosition x)) * S.read (interiorIndicator E)
  rw [← S.mul (interiorIndicator_bounded _) (translationWave_bounded _),
    ← S.mul (translationWave_bounded _) (interiorIndicator_bounded _)]
  exact congrArg S.read (funext fun _ => mul_comm _ _)

theorem JointSpectrum.recompress (E : ℝ) (Y : H →L[ℂ] H) :
    compressed (S.cut E) (compressed (S.cut E) Y) = compressed (S.cut E) Y := by
  have h := S.nested (e := E) le_rfl
  rw [compressed,compressed,← mul_assoc,← mul_assoc,h,mul_assoc _ (S.cut E) (S.cut E),h]

def JointSpectrum.fullShift (E : ℝ) (x : Momentum) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  if 0 ≤ E then (S.transport x).comp
    (ContinuousLinearMap.mulLeftRight ℂ _ (S.cut E) (S.cut E)) else 0

theorem JointSpectrum.fullShift_apply {E : ℝ} (he : 0 ≤ E) (x : Momentum)
    (Y : H →L[ℂ] H) : S.fullShift E x Y = S.transport x (compressed (S.cut E) Y) := by
  rw [JointSpectrum.fullShift,if_pos he]
  rfl

theorem JointSpectrum.fullShift_motion {E : ℝ} (he : 0 ≤ E) (x y : Momentum)
    (Y : H →L[ℂ] H) : S.fullShift E x (S.fullShift E y Y) = S.fullShift E (x+y) Y := by
  simp only [S.fullShift_apply he, ← S.transport_cut,S.recompress,S.transport_add]

theorem JointSpectrum.fullShift_norm (E : ℝ) (x : Momentum) : ‖S.fullShift E x‖ ≤ 1 := by
  by_cases he : 0 ≤ E
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro Y
    rw [S.fullShift_apply he,one_mul]
    exact (S.transport_bound _ _).trans
      (block_norm _ _ _ (S.cut_band E).contraction (S.cut_band E).contraction)
  rw [JointSpectrum.fullShift,if_neg he]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro Y
  rw [ContinuousLinearMap.zero_apply,norm_zero,one_mul]
  exact norm_nonneg _

theorem JointSpectrum.fullShift_cont (E : ℝ) (Y : H →L[ℂ] H) :
    Continuous (fun x => S.fullShift E x Y) := by
  by_cases he : 0 ≤ E
  · have h := (S.moving_regular Y he 1).cont
    convert h using 1
    funext x
    rw [S.fullShift_apply he,JointSpectrum.moving,one_smul]
  simp only [JointSpectrum.fullShift,if_neg he,ContinuousLinearMap.zero_apply]
  exact continuous_const

theorem JointSpectrum.fullShift_vacuum {Ω : H} (hΩ : S.cut 0 Ω = Ω)
    (E : ℝ) (x : Momentum) (Y : H →L[ℂ] H) :
    ‖S.interiorCut E (S.fullShift E x Y Ω)‖ ≤ ‖S.interiorCut E (Y Ω)‖ := by
  by_cases he : 0 ≤ E
  · have h : S.cut E Ω = Ω := by
      have h' := (S.nested he)
      have h'' := (S.cut_comm (energySymbol_bounded E) 0).eq
      change S.cut E * S.cut 0 = S.cut 0 * S.cut E at h''
      rw [← hΩ,← ContinuousLinearMap.mul_apply,h'',h']
    rw [S.fullShift_apply he,S.transport_apply,ContinuousLinearMap.mul_apply,
      show S.move (-x) Ω = Ω from S.fixed_of_ground hΩ _,ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply,(S.interiorCut_move E x).eq,ContinuousLinearMap.mul_apply,
      JointSpectrum.move,S.unitary,compressed,ContinuousLinearMap.mul_apply,h,
      ← ContinuousLinearMap.mul_apply,← mul_assoc,S.interior_nested,ContinuousLinearMap.mul_apply]
  simp [JointSpectrum.fullShift,he]

def JointSpectrum.shellMotion {Ω : H} (hΩ : S.cut 0 Ω = Ω) :
    ShellTranslations S.interiorCut Ω where
  shift := S.fullShift
  continuous := S.fullShift_cont
  norm := S.fullShift_norm
  vacuum := S.fullShift_vacuum hΩ

#print axioms XuGap.JointSpectrum.interiorCut_move
#print axioms XuGap.JointSpectrum.recompress
#print axioms XuGap.JointSpectrum.fullShift_apply
#print axioms XuGap.JointSpectrum.fullShift_motion
#print axioms XuGap.JointSpectrum.fullShift_norm
#print axioms XuGap.JointSpectrum.fullShift_cont
#print axioms XuGap.JointSpectrum.fullShift_vacuum

end XuGap
