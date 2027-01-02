import TargetLocalWard.Arcs

/-! Three independent real rotations at every actual link. The rotation order is fixed. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
abbrev Edge (N : ℕ+) := Lattice N × Fin 4
abbrev Line (N : ℕ+) := Edge N → ℝ
abbrev Frame (N : ℕ+) := Fin 3 → Line N

def links (x : Frame N) : GaugeField N :=
  fun e => arc 0 (x 0 e) * arc 1 (x 1 e) * arc 2 (x 2 e)

theorem links_zero : links (0 : Frame N) = 1 := by
  funext e
  simp [links,arc_zero]

def turn (a : Fin 3) : Frame N →L[ℝ] Frame N :=
  ContinuousLinearMap.pi fun b => if a = b then ContinuousLinearMap.proj b
    else -(ContinuousLinearMap.proj b)

theorem turn_apply (a b : Fin 3) (x : Frame N) (e : Edge N) :
    turn a x b e = reflectAxis a b (x b e) := by
  by_cases h : a = b <;> simp [turn,reflectAxis,h]

theorem turn_eq (a : Fin 3) (x : Frame N) :
    gaugeTransform (fun _ => pole a) (links x) = links (turn a x) := by
  funext e
  simp only [gaugeTransform,links,turn_apply,← mul_assoc,pass_arc]
  rw [mul_assoc _ (pole a),pass_arc,mul_assoc _ (arc 1 _),← mul_assoc,
    mul_assoc _ (pole a),pass_arc,← mul_assoc,mul_assoc _ (pole a),mul_inv_cancel,mul_one,mul_assoc]

end
end TargetLocalWard

#print axioms TargetLocalWard.Edge
#print axioms TargetLocalWard.Line
#print axioms TargetLocalWard.Frame
#print axioms TargetLocalWard.links
#print axioms TargetLocalWard.links_zero
#print axioms TargetLocalWard.turn
#print axioms TargetLocalWard.turn_apply
#print axioms TargetLocalWard.turn_eq
