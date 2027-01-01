import ChargeLimit.APSite
import ChargeLimit.FermiFourier

/-! Spin-color blocks and a single transfer of momentum. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}

abbrev Slot := Fin 4 × Fin 3
abbrev Block := Matrix Slot Slot ℂ

def block (A : FieldOp N) (p q : Lattice N) : Block :=
  Matrix.of fun u v => A (p,u) (q,v)

lemma block_apply (A : FieldOp N) (u v : Slot) :
    block A p q u v = A (p,u) (q,v) := rfl

lemma ext {A B : FieldOp N} (h : ∀ p q, block A p q = block B p q) : A = B :=
  Matrix.ext fun ⟨p,u⟩ ⟨q,v⟩ => congrFun (congrFun (h p q) u) v

lemma block_mul (A B : FieldOp N) : block (A * B) p q =
    ∑ l, block A p l * block B l q := by
  ext u v
  simp only [Matrix.sum_apply,block_apply,Matrix.mul_apply,Fintype.sum_prod_type]

lemma block_trace (A : FieldOp N) :
    A.trace = ∑ k, (block A k k).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,block_apply]

def band (τ : Lattice N → Lattice N) (b : Lattice N → Block) : FieldOp N :=
  Matrix.of fun u v => if u.1 = τ v.1 then b v.1 u.2 v.2 else 0

lemma band_eq (τ : Lattice N → Lattice N) (b : Lattice N → Block) :
    block (band τ b) p q = if p = τ q then b q else 0 := by
  ext u v
  simp only [block_apply,band,Matrix.of_apply]
  split_ifs <;> rfl

def diag (b : Lattice N → Block) := band id b

end ChargeLimit.Screening
