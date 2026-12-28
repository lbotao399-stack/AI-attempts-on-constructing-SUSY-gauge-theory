import XuGap.BoostFactorization
import XuGap.GivensSphere

/-!
# A compact family of real rotations covering the three-sphere

Use all normalized spinors and a closed half-circle. The polar angle
and the spinor are allowed to be redundant at both poles.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {u : WeylPair} (r : RestAxes B u)

abbrev SpinDirections := {u : WeylPair // spinRay u 0 = 1}
abbrev PoleAngles := SpinDirections × Set.Icc (-Real.pi) (0:ℝ)

theorem spinDirections_compact : CompactSpace SpinDirections := by
  apply isCompact_iff_compactSpace.mp
  have e : Continuous (fun u => spinRay u 0) :=
    by simp only [spinRay_time,Complex.normSq_eq_norm_sq]; fun_prop
  apply (isCompact_closedBall (0:WeylPair) 1).of_isClosed_subset
    (isClosed_eq e continuous_const)
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  intro i
  change spinRay u 0 = 1 at hu
  rw [spinRay_time,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hu
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    nlinarith [sq_nonneg ‖u 0‖,sq_nonneg ‖u 1‖]

theorem poleAngles_compact : CompactSpace PoleAngles := by
  haveI := spinDirections_compact
  infer_instance

theorem RestAxes.turn_pole (t : ℝ) :
    r.turn t timePole.val =
      Real.cos t • euclidAxis 0 + (-Real.sin t) • (spinRay u - euclidAxis 0) := by
  apply r.isom.injective
  change r.isom (r.turn t (euclidAxis 0)) = _
  rw [r.turn_axes,map_add,map_smul,map_smul,map_sub,r.turn_time,r.north,add_sub_cancel_left]
  ext j
  fin_cases j <;> simp [longPlane,euclidAxis_read]

def SpinKinematics.poleTurn (B : SpinKinematics Z.action) (a : PoleAngles) :=
  (B.rest a.1.property).turn a.2.val

theorem SpinKinematics.pole_onto (B : SpinKinematics Z.action) :
    Function.Surjective fun a => sphereTurn (B.poleTurn a) timePole := by
  intro w
  have e := split_square w.val
  rw [w.property] at e
  have k : -1 ≤ w.val 0 ∧ w.val 0 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg ‖(splitPosition w.val).2‖]
  let t := Real.arccos (w.val 0)
  have ht : -t ∈ Set.Icc (-Real.pi) 0 :=
    ⟨neg_le_neg (Real.arccos_le_pi _),neg_nonpos.mpr (Real.arccos_nonneg _)⟩
  have hc : Real.cos t = w.val 0 := Real.cos_arccos k.1 k.2
  have hs : Real.sin t = ‖(splitPosition w.val).2‖ := by
    have b := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg (w.val 0))
      (Real.arccos_le_pi _)
    change 0 ≤ Real.sin t at b
    nlinarith [Real.sin_sq_add_cos_sq t,norm_nonneg (splitPosition w.val).2]
  obtain ⟨u,hu,a⟩ := unitDirection (splitPosition w.val).2
  refine ⟨(⟨u,hu⟩,⟨-t,ht⟩),Subtype.ext ?_⟩
  change (B.rest hu).turn (-t) timePole.val = _
  rw [(B.rest hu).turn_pole,Real.cos_neg,Real.sin_neg,neg_neg,hc,hs,← a]
  exact (momentum_space w.val).symm

#print axioms XuGap.spinDirections_compact
#print axioms XuGap.poleAngles_compact
#print axioms XuGap.RestAxes.turn_pole
#print axioms XuGap.SpinKinematics.pole_onto

end XuGap
