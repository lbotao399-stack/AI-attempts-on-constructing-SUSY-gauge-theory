import SeaGeometry.Distance

/-! Length and occurrence counts of directed link variables. Reversing a path preserves all the counts. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ} [NeZero n]

def steps : {x y : Site n} → Walk x y → ℕ
  | _, _, .idle _ => 0
  | _, _, .edge _ _ => 1
  | _, _, .rev p => steps p
  | _, _, .join p q => steps p + steps q

def hits (l : Link n) : {x y : Site n} → Walk x y → ℕ
  | _, _, .idle _ => 0
  | _, _, .edge a μ => if (a,μ) = l then 1 else 0
  | _, _, .rev p => hits l p
  | _, _, .join p q => hits l p + hits l q

variable {x y z : Site n}

def shortest (p : Walk x y) : Prop := steps p = taxi x y

theorem path_length (p : Walk x y) : taxi x y ≤ steps p := by
  induction p with
  | idle a => rw [steps,taxi_self]
  | edge a μ => exact taxi_step a μ
  | rev p h => rw [steps,taxi_flip]; exact h
  | join p q h k => exact (taxi_triangle _ _ _).trans (Nat.add_le_add h k)

theorem parts {p : Walk x y} {q : Walk y z} (h : shortest (.join p q)) :
    shortest p ∧ shortest q := by
  unfold shortest at *
  rw [steps] at h
  have := taxi_triangle x y z
  have hp := path_length p
  have hq := path_length q
  omega

theorem unchanged (p : Walk x y) {U V : Config n}
    (h : ∀ l : Link n, 0 < hits l p → U l = V l) : readPath U p = readPath V p := by
  induction p with
  | idle a => rfl
  | edge a μ => exact h _ (by simp [hits])
  | rev p ih => rw [readPath,readPath,ih (fun l hl => h l (by rwa [hits]))]
  | join p q hp hq =>
    rw [readPath,readPath,hp (fun l hl => h l (by rw [hits]; omega)),
      hq (fun l hl => h l (by rw [hits]; omega))]

#print axioms XuGap.SeaGeometry.steps
#print axioms XuGap.SeaGeometry.hits
#print axioms XuGap.SeaGeometry.shortest
#print axioms XuGap.SeaGeometry.path_length
#print axioms XuGap.SeaGeometry.parts
#print axioms XuGap.SeaGeometry.unchanged

end XuGap.SeaGeometry
