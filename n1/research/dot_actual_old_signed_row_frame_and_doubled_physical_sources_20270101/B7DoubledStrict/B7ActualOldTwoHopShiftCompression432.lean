import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.Basic
/-! Exact generic finite matrix compression of a two-hop shift.
No band or interacting-law equivalence is implied. -/
noncomputable section
open scoped Matrix BigOperators
namespace B7ActualOldTwoHopShift
variable {S T A C:Type*} [Fintype T] [Fintype A] [Fintype C]
  [DecidableEq T] [DecidableEq A] [DecidableEq S]

def hop (next:T→T) (r:T→Matrix C C ℂ) :
    Matrix (T×A×C) (T×A×C) ℂ := fun i j=>
  if j.1=next i.1 ∧ i.2.1=j.2.1 then r i.1 i.2.2 j.2.2 else 0

theorem hop_square (next:T→T) (r:T→Matrix C C ℂ)
    (x y:T) (a b:A) (u v:C) :
    (hop (A:=A) next r * hop (A:=A) next r) (x,a,u) (y,b,v) =
      if y=next (next x) ∧ a=b then
        (r x*r (next x)) u v else 0 := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (next x)]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single a]
    · by_cases h : y=next (next x) ∧ a=b
      · simp [hop,h,Matrix.mul_apply]
      · simp [hop,h]
    · intro d _ hd
      simp [hop,Ne.symm hd]
    · simp
  · intro z _ hz
    simp [hop,hz]
  · simp

def nodeMode (node:S→T) (i:S×A×C) : T×A×C := (node i.1,i.2)
theorem compressed_two_hop (node:S→T) (nextF:T→T) (nextC:S→S)
    (r:T→Matrix C C ℂ) (inj:Function.Injective node)
    (hnext:∀x,node (nextC x)=nextF (nextF (node x))) :
    ((hop (A:=A) nextF r * hop (A:=A) nextF r).submatrix (nodeMode node) (nodeMode node)) =
      hop (A:=A) nextC (fun x=>r (node x)*r (nextF (node x))) := by
  classical
  ext i j
  rcases i with ⟨x,a,u⟩
  rcases j with ⟨y,b,v⟩
  change _ = _
  rw [Matrix.submatrix_apply]
  simp only [nodeMode,hop_square,←hnext x,inj.eq_iff,hop]

end B7ActualOldTwoHopShift
