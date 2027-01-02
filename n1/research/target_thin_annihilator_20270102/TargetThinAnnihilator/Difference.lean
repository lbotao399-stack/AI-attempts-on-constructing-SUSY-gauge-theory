import TargetThinAnnihilator.Readings
import TargetThinAnnihilator.Functional

/-! Equality of the two physical integrands with and without the additional quadratic form, including the Wilson support restriction. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
variable {α : Type*} (t : α → ℕ) (x : α → Lattice N)
    (F : α → Observable N) (w : List α) (L R : Observable N)
def clearWord (β : ℝ) (c : SU2 → ℝ) :=
  ∀ U, wilsonWeight β c U ≠ 0 →
    separatePieces (balls t x) (fun a => F a U) w ∧
    freeOf (region (balls t x) w) (L U) ∧ freeOf (region (balls t x) w) (R U)

theorem replacement_at (hs : clearWord t x F w L R β c) (U : Links N) :
    physical β c (originalProduct F w L R) U (gaussianOn (defect t x w U)) =
      density β c (reducedProduct t x F w L R) U := by
  unfold defect
  rw [physical_mask]
  by_cases hu : wilsonWeight β c U = 0
  · simp only [density, hu, Complex.ofReal_zero, zero_mul]
  obtain ⟨ha,hb,hd⟩ := hs U hu
  apply congrArg (fun z : ℂ => (wilsonWeight β c U : ℂ) * z)
  exact (separated_formula (balls t x) (fun a => F a U) (charge N * dirac U)
    ha hb hd).symm

theorem initial_edges {r : ℕ} (hr : 0 < r) (hw : w.Pairwise (clearance t x r))
    (U : Links N) : available (defect t x w U) (marked t x w) [] := by
  intro i j he
  obtain ⟨_,hi,hj,_⟩ := live_edge t x hr hw he
  exact ⟨Or.inl hi, Or.inl hj⟩

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.clearWord
#print axioms TargetThinAnnihilator.replacement_at
#print axioms TargetThinAnnihilator.initial_edges
