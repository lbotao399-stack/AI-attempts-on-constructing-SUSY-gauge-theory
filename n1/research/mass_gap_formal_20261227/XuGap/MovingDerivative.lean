import XuGap.NullGenerator
import XuGap.GradedVariation

/-!
# Translation derivative of a moving bounded observation

The two group factors are differentiated in norm on the true
energy band. The translated operator itself need not be norm smooth.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {E r : ℝ} {f : FourMomentum → ℂ} {v : Momentum}
  (Y : H →L[ℂ] H)

theorem JointSpectrum.bandWave_transport (S : JointSpectrum H) (x : Momentum) :
    S.transport x (compressed (S.cut E) Y) = S.bandWave E x * Y * S.bandWave E (-x) := by
  have h : Commute (S.move (-x)) (S.cut E) := S.U_cut _ _
  simp only [S.transport_apply,compressed,JointSpectrum.bandWave,mul_assoc,h.eq]

theorem JointSpectrum.moving_near (S : JointSpectrum H) (E r : ℝ) (x v : Momentum) (t : ℝ) :
    S.moving Y E r (x + t • v) = S.bandWave E (t • (r • v)) *
      S.moving Y E r x * S.bandWave E (t • (-(r • v))) := by
  rw [JointSpectrum.moving,add_comm x,smul_add,S.transport_add,smul_comm r t,
    S.transport_cut,JointSpectrum.moving,S.transport_cut,smul_neg]
  rw [← S.transport_cut (t • r • v),S.bandWave_transport]
  have h₁ (u) : S.bandWave E u * S.cut E = S.bandWave E u := by
    rw [JointSpectrum.bandWave,mul_assoc,S.nested le_rfl]
  have h₂ (u) : S.cut E * S.bandWave E u = S.bandWave E u := by
    have hc : Commute (S.move u) (S.cut E) := S.U_cut _ _
    rw [JointSpectrum.bandWave,← mul_assoc,hc.symm.eq,mul_assoc,S.nested le_rfl]
  rw [S.transport_cut (r • x),compressed,← mul_assoc (S.bandWave _ _),
    ← mul_assoc (S.bandWave _ _),h₁,mul_assoc _ (S.cut E),h₂]

theorem DirectionSymbol.derivative (h : DirectionSymbol E (r • v) f)
    (S : JointSpectrum H) (x : Momentum) :
    HasLineDerivAt ℝ (S.moving Y E r) (translationAction (S.read f) (S.moving Y E r x)) x v := by
  let B := S.moving Y E r x
  have hu : S.cut E * B = B := by
    unfold B JointSpectrum.moving
    rw [S.transport_cut,compressed,← mul_assoc,← mul_assoc,S.nested le_rfl]
  have hv : B * S.cut E = B := by
    unfold B JointSpectrum.moving
    rw [S.transport_cut,compressed,mul_assoc,S.nested le_rfl]
  have d := ((S.bandWave_slope h).mul_const B).mul (S.bandWave_slope h.neg)
  simp only [zero_smul,neg_zero,S.bandWave_zero,hu,mul_assoc _ B (S.cut E),hv,S.scale _ h.1,
    neg_one_smul,smul_neg,mul_neg,mul_smul_comm,smul_mul_assoc] at d
  rw [HasLineDerivAt]
  simp_rw [S.moving_near,smul_neg]
  change HasDerivAt _ (Complex.I • (S.read f * B - B * S.read f)) (0:ℝ)
  rw [smul_sub,sub_eq_add_neg]
  exact d

variable {ι L : Type*} [Group L] [TopologicalSpace L] [CompleteSpace H]
  (X : ContinuumSector S L ι) (he : 0 < E) (hr : 0 < r)

theorem ContinuumSector.moving_null (z : ℂ) (x : Momentum) :
    HasLineDerivAt ℝ (S.moving Y E r)
      (translationAction (X.fields.susy.scaledRealCut z X.energy he hr *
        X.fields.susy.scaledRealCut z X.energy he hr) (S.moving Y E r x)) x ((2:ℝ) • nullChart z) := by
  obtain ⟨f,h,hg⟩ := X.null_generator he hr z
  rw [← hg]
  exact h.derivative Y S x

#print axioms XuGap.JointSpectrum.bandWave_transport
#print axioms XuGap.JointSpectrum.moving_near
#print axioms XuGap.DirectionSymbol.derivative
#print axioms XuGap.ContinuumSector.moving_null

end XuGap
