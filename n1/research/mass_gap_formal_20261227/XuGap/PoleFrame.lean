import XuGap.PoleDirections
import XuGap.DottedColumns

/-!
# Continuous spin matrices in the two directions of the frame change

The selected lifts in the full group need no continuity assumption.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {u : WeylPair} (r : RestAxes B u)

theorem RestAxes.frame_line (v : WeylPair) :
    B.matrix r.rot v = dottedDet v (conj (oppositeColumn u)) • spinUnit 0 +
      dottedDet u v • spinUnit 1 := by
  have k : dottedDet u (conj (oppositeColumn u)) = 1 := by
    simpa [dottedDet] using congrArg (conj : ℂ → ℂ) (oppositeColumn_det r.lab)
  conv_lhs => rw [dotted_resolution k v]
  rw [map_add,map_smul,map_smul,r.first,show B.matrix r.rot (conj (oppositeColumn u)) =
    spinUnit 1 from r.align 1]

theorem RestAxes.unframe_line (v : WeylPair) :
    B.matrix r.rot⁻¹ v = v 0 • u + v 1 • conj (oppositeColumn u) := by
  conv_lhs => rw [← spinUnit_expansion v]
  rw [map_add,map_smul,map_smul,r.reverse,r.reverse]
  rfl

variable (B)

def SpinKinematics.orient (a : PoleAngles) := (B.rest a.1.property).rot

theorem SpinKinematics.frame_continuous (v : WeylPair) :
    Continuous fun a => B.matrix (B.orient a) v := by
  have hx (i : Fin 2) : Continuous (fun a : PoleAngles => a.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  simp [orient,RestAxes.frame_line,dottedDet,oppositeColumn]
  simp only [starRingEnd_apply]
  fun_prop

theorem SpinKinematics.unframe_continuous (v : WeylPair) :
    Continuous fun a => B.matrix (B.orient a)⁻¹ v := by
  have hx (i : Fin 2) : Continuous (fun a : PoleAngles => a.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  apply continuous_pi
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    simp [orient,RestAxes.unframe_line,oppositeColumn] <;>
      simp only [starRingEnd_apply] <;> fun_prop

#print axioms XuGap.RestAxes.frame_line
#print axioms XuGap.RestAxes.unframe_line
#print axioms XuGap.SpinKinematics.frame_continuous
#print axioms XuGap.SpinKinematics.unframe_continuous

end XuGap
