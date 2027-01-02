import TargetThinAnnihilator.Dual

/-! Full spin and colour access to a differentiated lattice site recovers precisely the tests with no generator at that site. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
def outside (t : ℕ) (x : Lattice N) (W : Grassmann N) : Prop :=
  ∀ i : Component N, distance i.1 x ≤ t → absent i W

theorem recover (W : Grassmann N) (i : Component N) :
    row (charge N) (fun j => cutRow (charge N) j W) i = -Paper.deriv i W := by
  unfold cutRow
  rw [← row_mul, field_square, row_neg, row_one]

theorem cuts {t : ℕ} {x : Lattice N} {W : Grassmann N} :
    outside t x W ↔ ∀ i : Component N, distance i.1 x ≤ t → cutRow (charge N) i W = 0 := by
  refine ⟨fun h i hi => absent_cut (h i hi), ?_⟩
  intro h i hi j he _
  have z : row (charge N) (fun k => cutRow (charge N) k W) j = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : j.1 = k.1
    · dsimp only
      rw [h k (by rwa [← hk, he]), smul_zero]
    · simp [charge, onSpin, hk]
  rw [recover, neg_eq_zero] at z
  rw [drop_spec, z, zero_mul, sub_zero]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.outside
#print axioms TargetThinAnnihilator.recover
#print axioms TargetThinAnnihilator.cuts
