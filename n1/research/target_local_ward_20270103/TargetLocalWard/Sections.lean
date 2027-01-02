import TargetLocalWard.Route

/-! The anchor of each connected component is chosen once, independently of all test profiles and configurations. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
variable {P : Set (Edge N)} {v w z : Lattice N}
def component (P : Set (Edge N)) : Setoid (Lattice N) where
  r v w := Nonempty (Route P v w)
  iseqv := ⟨fun v => ⟨.stay v⟩,fun ⟨p⟩ => ⟨.back p⟩,fun ⟨p⟩ ⟨q⟩ => ⟨.join p q⟩⟩

def root (P : Set (Edge N)) (v : Lattice N) : Lattice N :=
  (Quotient.mk (component P) v).out

theorem root_eq {e : Edge N} (he : e ∈ P) :
    root P e.1 = root P (e.1 + unitStep e.2) :=
  congrArg Quotient.out (Quotient.sound (s:=component P) (show Nonempty (Route P _ _) from
    ⟨Route.link e he⟩))

def spoke (P : Set (Edge N)) (v : Lattice N) : Route P v (root P v) :=
  Classical.choice (show Nonempty (Route P v (root P v)) from
    Quotient.exact (s:=component P) (Quotient.out_eq (Quotient.mk (component P) v)).symm)

def circuit {e : Edge N} (he : e ∈ P) : Route P e.1 e.1 :=
  ((Route.link e he).join (spoke P (e.1 + unitStep e.2))).join
    ((root_eq he) ▸ (spoke P e.1).back)

end
end TargetLocalWard

#print axioms TargetLocalWard.component
#print axioms TargetLocalWard.root
#print axioms TargetLocalWard.root_eq
#print axioms TargetLocalWard.spoke
#print axioms TargetLocalWard.circuit
