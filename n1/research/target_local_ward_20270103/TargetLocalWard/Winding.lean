import TargetLocalWard.Smooth
import TargetLocalWard.Loop
import TargetLocalWard.Cosine

/-! An actual winding trace has a nonzero quadratic response to a link-type constant. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
theorem smooth_path (i : Fin 4) (v : Lattice N) (n : ℕ) :
    Smooth (fun x => path (links x) i v n) := by
  induction n with
  | zero =>
    simp only [path]
    exact fun _ _ => contDiff_const
  | succ n ih =>
    simp only [path]
    exact ih.mul (smooth_link _)

theorem circle_smooth (i : Fin 4) (v : Lattice N) :
    ContDiff ℝ 6 (readField (ordered N) (circle i v)) :=
  (smooth_path i v N.val).read

theorem circle_hessian (a : Fin 3) (i : Fin 4) (v : Lattice N) :
    hess (readField (ordered N) (circle i v))
      (axis a (fun _ => 1)) (axis a (fun _ => 1)) = (N.val : ℝ) ^ 2 :=
  cosine_direction ((circle_smooth i v).of_le (by norm_num)).contDiffAt _ _
    (circle_axis (ordered N) a i v)

theorem circle_positive (a : Fin 3) (i : Fin 4) (v : Lattice N) :
    0 < hess (readField (ordered N) (circle i v))
      (axis a (fun _ => 1)) (axis a (fun _ => 1)) := by
  rw [circle_hessian]
  positivity

end
end TargetLocalWard

#print axioms TargetLocalWard.smooth_path
#print axioms TargetLocalWard.circle_smooth
#print axioms TargetLocalWard.circle_hessian
#print axioms TargetLocalWard.circle_positive
