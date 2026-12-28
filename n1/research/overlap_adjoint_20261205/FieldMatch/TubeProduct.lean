import TubeFields

/-! # A norm-holomorphic continuation of both orders of the centered product -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



variable (C : MultipletChart Z₀ F) {z : Tube}

def tubeCross (C : MultipletChart Z₀ F) (v w : V) (d : ℝ) (z : Tube) :=
  tubeLeft C v d z * tubeRight C w d z

def tubeMixed (C : MultipletChart Z₀ F) (v w : V) (d : ℝ) (z : Tube) :=
  tubeCross C v w d z + tubeCross C w v d z

theorem tube_cross_diff (v w : V) (d : ℝ) (hz : tubeInside z) :
    DifferentiableAt ℂ (tubeCross C v w d) z :=
  (tube_left_diff C v d hz).mul (tube_right_diff C w d hz)

theorem tube_mixed_diff (v w : V) (d : ℝ) (hz : tubeInside z) :
    DifferentiableAt ℂ (tubeMixed C v w d) z :=
  (tube_cross_diff C v w d hz).add (tube_cross_diff C w v d hz)

omit [CompleteSpace H] in
theorem tube_square (J : JointSpectrum H) (hz : tubeInside z) :
    tubeRead J (tubeHalf z) * tubeRead J (tubeHalf z) = tubeRead J z := by
  rw [tube_read_mul J (tube_half hz) (tube_half hz)]
  apply congrArg (tubeRead J)
  apply ContinuousLinearMap.ext
  intro p
  simp only [tubeHalf,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem tube_cross_limit (v w : V) (d : ℝ) (hz : tubeInside z) :
    Tendsto (fun e => tubeEnd J d z * (C.full v e * tubeRead J z * C.full w e) * tubeEnd J d z)
      atTop (𝓝 (tubeCross C v w d z)) := by
  refine ((tube_left_limit C v d hz).mul (tube_right_limit C w d hz)).congr'
    (Eventually.of_forall fun e => ?_)
  simp only [Pi.mul_apply,mul_assoc,← mul_assoc (tubeRead J (tubeHalf z))
    (tubeRead J (tubeHalf z)),tube_square J hz]

theorem tube_cross_slice (v w : V) (d : ℝ) {u : FourMomentum} (hu : 0 < u.1) :
    tubeCross C v w d (tubePosition u) = separated_cross C v w u d := by
  refine tendsto_nhds_unique (tube_cross_limit C v w d (tube_position hu))
    ((cross_limit C v w u hu.ne' d).congr' (Eventually.of_forall fun e => ?_))
  rw [cross_expansion,tube_euclidean J hu,tube_external J hu,end_left,end_right,
    (J.cut_comm (external_bounded u d) d).eq]

theorem tube_mixed_slice (v w : V) (d : ℝ) {u : FourMomentum} (hu : 0 < u.1) :
    tubeMixed C v w d (tubePosition u) = separated_mixed C v w u d := by
  rw [tubeMixed,tube_cross_slice C v w d hu,tube_cross_slice C w v d hu,sep_mixed C v w hu.ne']
  rfl

#print axioms XuGap.EnergyUnits.tube_cross_diff
#print axioms XuGap.EnergyUnits.tube_mixed_diff
#print axioms XuGap.EnergyUnits.tube_square
#print axioms XuGap.EnergyUnits.tube_cross_limit
#print axioms XuGap.EnergyUnits.tube_cross_slice
#print axioms XuGap.EnergyUnits.tube_mixed_slice

end EnergyUnits
end XuGap
