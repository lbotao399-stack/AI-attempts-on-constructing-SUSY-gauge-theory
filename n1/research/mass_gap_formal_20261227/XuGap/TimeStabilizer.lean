import XuGap.AxisIsometry
import XuGap.FrameMatrix

/-!
# The stabilizer of the time axis fixes the energy coordinate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {u : WeylPair} (r : RestAxes B u)

variable (A : LorentzAction J Λ)

omit [CompleteSpace H] [MeasurableSpace Λ] in
theorem LorentzAction.time_space (g : Λ) (v : Momentum) :
    (A.onMomenta g v 0)^2 - ‖(splitPosition (A.onMomenta g v)).2‖^2 =
      (v 0)^2 - ‖(splitPosition v).2‖^2 := by
  have a : splitPosition (A.onMomenta g v) = A.momentum g (splitPosition v) := split_joint _
  have b := A.mass g (splitPosition v)
  rw [← a] at b
  exact b

omit [CompleteSpace H] [MeasurableSpace Λ] in
theorem LorentzAction.axis_image (g : Λ) :
    0 ≤ A.onMomenta g (euclidAxis 0) 0 ∧
    (A.onMomenta g (euclidAxis 0) 0)^2 -
      ‖(splitPosition (A.onMomenta g (euclidAxis 0))).2‖^2 = 1 := by
  have e : (splitPosition (euclidAxis 0)).2 = 0 := by
    ext i
    change euclidAxis 0 i.succ = 0
    rw [euclidAxis_read,if_neg (Ne.symm (Fin.succ_ne_zero i))]
  have a : ‖(splitPosition (euclidAxis 0)).2‖ ≤ (splitPosition (euclidAxis 0)).1 := by
    rw [e,norm_zero]
    change 0 ≤ euclidAxis 0 0
    simp [euclidAxis_read]
  exact ⟨(norm_nonneg _).trans (A.cone g _ a),
    by rw [A.time_space,e]; simp [euclidAxis_read]⟩

variable (B) in
include B in
theorem SpinKinematics.stabilizer (g : Λ)
    (h : Z.action.onMomenta g (euclidAxis 0) = euclidAxis 0) (v : Momentum) :
    Z.action.onMomenta g v 0 = v 0 := by
  have e (k : Momentum) :
      2 * (Z.action.onMomenta g k 0)^2 - ‖Z.action.onMomenta g k‖^2 =
        2 * (k 0)^2 - ‖k‖^2 := by
    rw [split_square,split_square]
    linarith [Z.action.time_space g k]
  have b := e (euclidAxis 0 + v)
  have c : Z.action.onMomenta g (euclidAxis 0 + v) = euclidAxis 0 + Z.action.onMomenta g v :=
    (map_add (B.linearMomenta g) _ _).trans (congrArg (· + Z.action.onMomenta g v) h)
  rw [c,norm_add_sq_real,norm_add_sq_real,euclidAxis_inner,euclidAxis_inner,
    PiLp.add_apply,PiLp.add_apply,euclidAxis_read,if_pos rfl] at b
  linarith [e v]

#print axioms XuGap.LorentzAction.time_space
#print axioms XuGap.LorentzAction.axis_image
#print axioms XuGap.SpinKinematics.stabilizer

end XuGap
