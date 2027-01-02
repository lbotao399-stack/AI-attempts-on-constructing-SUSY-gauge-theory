import TargetThinGluino.Absent
import TargetReconstruction.Bare.Reading

/-! A single finite set of site and colour offsets works through every torus reduction, with the actual seam signs. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetReconstruction BareReading

def avoids (S : Finset (Point × Fin 3)) (x : Lattice N) (i : Component N) : Prop :=
  ∀ q ∈ S, offset x q.1 = i.1 → q.2 ≠ i.2.2

def liveIn (v : TargetReconstruction.Links → Gluinos) (S : Finset (Point × Fin 3)) : Prop :=
  ∀ (k : ℕ+) (x : Lattice k) (U : GaugeField (k*2)) (i : Component k), avoids S x i →
    absent i (seenGluinos x (v (seenLinks x U)))

theorem live_letter (q : Point × Fin 4 × Fin 3) :
    liveIn (fun _ => bareGluino q) {(q.1, q.2.2)} := by
  intro k x U i h j hj hj'
  have e : (offset x q.1, q.2) ≠ j := by
    intro z
    exact h (q.1,q.2.2) (Finset.mem_singleton_self _)
      ((congrArg Prod.fst z).trans hj) ((congrArg (fun p : Component k => p.2.2) z).trans hj')
  rw [seen, map_smul]
  change _ • subst (Paper.drop j) (gen (offset x q.1, q.2)) = _
  rw [drop_gen, if_neg e]
  rfl

theorem live_scalar (a : TargetReconstruction.Links → ℂ) :
    liveIn (fun U => algebraMap ℂ Gluinos (a U)) ∅ := by
  intro k x U i _ j _ _
  simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one]

end
end TargetThinGluino

#print axioms TargetThinGluino.avoids
#print axioms TargetThinGluino.liveIn
#print axioms TargetThinGluino.live_letter
#print axioms TargetThinGluino.live_scalar
