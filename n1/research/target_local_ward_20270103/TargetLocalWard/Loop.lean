import TargetLocalWard.Trace

/-! The fundamental holonomy along a whole coordinate circle. The power law is measured before taking a limit. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
def path (U : GaugeField N) (i : Fin 4) (v : Lattice N) : ℕ → SU2
  | 0 => 1
  | n + 1 => path U i v n * U (v + n • unitStep i,i)

theorem path_gauge (g : Lattice N → SU2) (U : GaugeField N) (i : Fin 4) (v : Lattice N)
    (n : ℕ) : path (gaugeTransform g U) i v n =
      g v * path U i v n * (g (v + n • unitStep i))⁻¹ := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path,path,ih]
    simp only [gaugeTransform, add_smul,one_smul,← add_assoc]
    group

theorem periodic (v : Lattice N) (i : Fin 4) : v + N.val • unitStep i = v := by
  ext j
  simp [nsmul_eq_mul]

def circle (i : Fin 4) (v : Lattice N) (U : GaugeField N) := deficit (path U i v N.val)

theorem circle_law (ρ : Chart N) (i : Fin 4) (v : Lattice N) :
    PatchLaw ρ Set.univ (circle i v) := by
  apply of_invariant
  · intro g U
    rw [circle,path_gauge,periodic,class_function]
    rfl
  · intro U V h
    rw [show U = V from funext fun e => h e (Set.mem_univ _)]

theorem path_constant (ρ : Chart N) (a : Fin 3) (t : ℝ) (i : Fin 4) (v : Lattice N)
    (n : ℕ) : path (ρ.field (axis a (fun _ => t))) i v n = arc a (n * t) := by
  induction n with
  | zero => simp [path,arc_zero]
  | succ n ih => rw [path,ih,ρ.on_axis,←arc_add,Nat.cast_succ,add_mul,one_mul]

theorem circle_axis (ρ : Chart N) (a : Fin 3) (i : Fin 4) (v : Lattice N) (t : ℝ) :
    readField ρ (circle i v) (t • axis a (fun _ => 1)) = 1 - Real.cos (N.val * t) := by
  rw [← map_smul,readField,circle]
  have h : t • (fun _ : Edge N => (1:ℝ)) = fun _ => t := by funext e; simp
  rw [h,path_constant,deficit_arc]

end
end TargetLocalWard

#print axioms TargetLocalWard.path
#print axioms TargetLocalWard.path_gauge
#print axioms TargetLocalWard.periodic
#print axioms TargetLocalWard.circle
#print axioms TargetLocalWard.circle_law
#print axioms TargetLocalWard.path_constant
#print axioms TargetLocalWard.circle_axis
