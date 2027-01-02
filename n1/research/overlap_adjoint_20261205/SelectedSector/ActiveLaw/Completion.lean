import WindowLog.Actual

/-! Restrict the actual identity completion. The discarded summand has determinant one. The active covariance uses exactly its own inherited submatrix. -/
namespace XuGap.ActiveLaw
noncomputable section
open scoped BigOperators

open Matrix MeasureTheory Filter Topology
open WindowLog (Split)
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C : Matrix G G ℝ} {s : Finset G} {g : ℝ} {z : G → ℝ}

def active (s : Finset G) (A : Matrix G G ℝ) : Matrix s s ℝ :=
  A.submatrix Subtype.val Subtype.val

def fill (s : Finset G) (v : s → ℝ) (i : G) := if h : i ∈ s then v ⟨i,h⟩ else 0

omit [Fintype G] [DecidableEq G] in
theorem active_pos (p : A.PosDef) (s : Finset G) : (active s A).PosDef :=
  p.submatrix Subtype.val_injective

variable (h : ∀ i, i ∉ s → Split A i 1)

omit [Fintype G] in
include h in
theorem decomposition :
    let e := Equiv.sumCompl (fun i => i ∈ s)
    A.submatrix e e = fromBlocks (active s A) 0 0 (1 : Matrix {i // i ∉ s} {i // i ∉ s} ℝ) := by
  ext (i|i) (j|j)
  · rfl
  · have ne : j.val ≠ i.val := fun e => j.property (e.symm ▸ i.property)
    change A i.val j.val = 0
    rw [(h j j.property i).2,Matrix.one_apply,if_neg ne,mul_zero]
  · have ne : i.val ≠ j.val := fun e => i.property (e.symm ▸ j.property)
    change A i.val j.val = 0
    rw [(h i i.property j).1,Matrix.one_apply,if_neg ne,mul_zero]
  change A i.val j.val = (1 : Matrix {i // i ∉ s} {i // i ∉ s} ℝ) i j
  simp only [(h i i.property j).1,Matrix.one_apply,one_mul,Subtype.val_inj]

include h in
theorem determinant : A.det = (active s A).det := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sumCompl (fun i => i ∈ s)) A,
    decomposition h,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.active
#print axioms XuGap.ActiveLaw.fill
#print axioms XuGap.ActiveLaw.active_pos
#print axioms XuGap.ActiveLaw.decomposition
#print axioms XuGap.ActiveLaw.determinant
