import TargetBareDifferences.Slide
import TargetBareDifferences.Assemble

/-! Universal linear labels and a schedule-dependent realization. The labels do not use the mesh. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

def centred (r : ℝ) (z : Point) : End :=
  (r : ℂ) • (slide z - slide (-z))

def jets (r : ℝ) (F : End) : Path → End
  | [] => F
  | a :: w => (centred r (disp a)).comp (jets r F w)

def field (r : ℝ) (F : End) : End := assemble (jets r F)

def push (a : Axis) : End := assemble (fun w => writePath (a :: w))

def derivative (i : Fin 4) : End :=
  (2 : ℂ)⁻¹ • (push (i,false) - push (i,true))

theorem keep (r : ℝ) (F : End) (v : Bare) : field r F (writePath [] v) = F v :=
  component (jets r F) [] v

theorem field_push (r : ℝ) (F : End) (a : Axis) (v : Bare) :
    field r F (push a v) = centred r (disp a) (field r F v) := by
  unfold field push
  rw [through, postcompose]
  rfl

theorem negative (r : ℝ) (z : Point) : centred r (-z) = -centred r z := by
  rw [centred, centred, neg_neg]
  module

theorem field_derivative (r : ℝ) (F : End) (i : Fin 4) (v : Bare) :
    field r F (derivative i v) = centred r (Pi.single i 1) (field r F v) := by
  have e : disp (i,true) = -(Pi.single i 1 : Point) := by
    funext k; simp [disp, Pi.single_apply]; split <;> simp
  have k : disp (i,false) = Pi.single i 1 := rfl
  simp only [derivative, LinearMap.smul_apply, LinearMap.sub_apply, map_smul,
    map_sub, field_push, e, k, negative, LinearMap.neg_apply]
  module

theorem differentiated_seed (r : ℝ) (F : End) (i : Fin 4) (v : Bare) :
    field r F (derivative i (writePath [] v)) =
      centred r (Pi.single i 1) (F v) := by
  rw [field_derivative, keep]

theorem arbitrary_order (r : ℝ) (F : End) (w : Path) (v : Bare) :
    field r F (writePath w v) = jets r F w v := component _ _ _

end
end TargetBareDifferences

#print axioms TargetBareDifferences.centred
#print axioms TargetBareDifferences.jets
#print axioms TargetBareDifferences.field
#print axioms TargetBareDifferences.push
#print axioms TargetBareDifferences.derivative
#print axioms TargetBareDifferences.keep
#print axioms TargetBareDifferences.field_push
#print axioms TargetBareDifferences.negative
#print axioms TargetBareDifferences.field_derivative
#print axioms TargetBareDifferences.differentiated_seed
#print axioms TargetBareDifferences.arbitrary_order
