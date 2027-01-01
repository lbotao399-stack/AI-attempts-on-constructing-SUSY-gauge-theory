import ActualOldOrderedCompactMinRootChord432
import OriginalActualRepairCompactAngle851
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Exact original real compact near-identity angle bound and
small root frame radius under the literal complete compact
minimizing objective. All unitary branches obey the chord bound. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
noncomputable section

theorem actualOldCompactAngleLeChord432(u:SU2):
    angle u≤(Real.pi/2)*chord u:=by
  have hθ0:0≤angle u:=Real.arccos_nonneg _
  have hθπ:angle u≤Real.pi:=Real.arccos_le_pi _
  have hs0:0≤Real.sin (angle u/2):=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hs:chord u=2*Real.sin (angle u/2):=by
    have hch:=chord_sq u
    rw [←nativeAngleCos u] at hch
    have hh:=Real.cos_two_mul (angle u/2)
    rw [show 2*(angle u/2)=angle u by ring] at hh
    have hc0:0≤chord u:=Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hc0 (by positivity : 0≤2*Real.sin (angle u/2))).mp
    nlinarith [Real.sin_sq_add_cos_sq (angle u/2)]
  have hc:=Real.mul_le_sin (x:=angle u/2) (by linarith) (by linarith)
  have hcp:=mul_le_mul_of_nonneg_left hc Real.pi_pos.le
  have he:Real.pi*(2/Real.pi*(angle u/2))=angle u:=by field_simp
  rw [he] at hcp
  rw [hs]
  linarith

variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem actualOldOrderedCompactMinRootAngle432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(h:I→SU2)(ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (hmin:∀f,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) f)
    (r0 i:I):
    angle ((h r0)⁻¹*h i)≤(Real.pi/2)*(Real.sqrt ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)+1)*ε:=by
  calc
    _≤(Real.pi/2)*chord ((h r0)⁻¹*h i):=actualOldCompactAngleLeChord432 _
    _≤(Real.pi/2)*((Real.sqrt ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)+1)*ε):=
      mul_le_mul_of_nonneg_left
        (actualOldOrderedCompactMinRootChord432 U r lift σ h ε hε hW hmin r0 i) (by positivity)
    _=_:=by ring
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrderedCompactMinRootAngle432
