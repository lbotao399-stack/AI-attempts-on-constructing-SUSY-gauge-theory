import TargetThinPolynomials.Algebra
import TargetThinGluino.Offsets
import TargetThinGluino.Decay

/-! The actual fundamental matrix entries and the staggered seam signs both have norm at most one. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
open TargetReconstruction BareReading
attribute [local instance] YM.CF.opCStarAlgebra

theorem link_le (g : SU2) (i j : Fin 2) : ‖g.val i j‖ ≤ 1 :=
  (YM.CF.norm_entry g.val i j).trans (CStarRing.norm_of_mem_unitary (unitary_su g)).le

theorem norm_signs (x : Lattice N) (z : Point) : ‖signs x z‖ = 1 := by
  simp [signs, norm_prod, seamSign]

theorem costs.scalar (u : GaugeField (N*2) → ℂ) (h : ∀ U, ‖u U‖ ≤ B) :
    costs 0 B (fun U => algebraMap ℂ (Grassmann N) (u U)) := by
  have e : (fun U => u U • word ([] : List (Component N))) =
      (fun U => algebraMap ℂ (Grassmann N) (u U)) := by
    funext U
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  rw [← e]
  exact costs.atom [] u h

theorem costs.generator (x : Lattice N) (q : Point × Fin 4 × Fin 3) :
    costs 1 1 (fun _ => seenGluinos x (bareGluino q)) := by
  have e : word [(offset x q.1,q.2)] = gluino (offset x q.1,q.2) := by
    simp [word]
    rfl
  have h := costs.atom [(offset x q.1,q.2)]
    (fun _ => signs x q.1) (fun _ => (norm_signs x q.1).le)
  simp only [seen, e] at *
  exact h

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.link_le
#print axioms TargetThinPolynomials.norm_signs
#print axioms TargetThinPolynomials.costs.scalar
#print axioms TargetThinPolynomials.costs.generator
