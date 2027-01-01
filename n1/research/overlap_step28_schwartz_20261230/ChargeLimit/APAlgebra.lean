import ChargeLimit.APTransform
import ChargeLimit.APBlocks

/-! Calculus of site-momentum blocks, without normalizing the spin or color trace. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}

def slice (cut : Lattice N) (A : FieldOp N) := block (hat cut A)

variable (cut : Lattice N) (A B : FieldOp N) (p q : Lattice N)

lemma s_mul : slice cut (A * B) p q = ∑ k, slice cut A p k * slice cut B k q := by
  rw [slice,hat_mul,block_mul]
  rfl

lemma s_add : slice cut (A + B) p q = slice cut A p q + slice cut B p q := by
  simp only [slice,hat,Matrix.add_mul,Matrix.mul_add]
  rfl

lemma s_sub : slice cut (A - B) p q = slice cut A p q - slice cut B p q := by
  simp only [slice,hat,Matrix.sub_mul,Matrix.mul_sub]
  rfl

lemma s_neg : slice cut (-A) p q = -slice cut A p q := by
  simp only [slice,hat,neg_mul,mul_neg]
  rfl

lemma s_scale (r : ℝ) : slice cut (r • A) p q = r • slice cut A p q := by
  simp only [slice,hat,smul_mul_assoc,mul_smul_comm]
  rfl

lemma s_smul (z : ℂ) : slice cut (z • A) p q = z • slice cut A p q := by
  simp only [slice,hat,smul_mul_assoc,mul_smul_comm]
  rfl

lemma s_star : slice cut (star A) p q = star (slice cut A q p) := by
  rw [slice,hat_star]
  rfl

lemma s_one : slice cut 1 p q = if p = q then 1 else 0 := by
  rw [slice,hat_one]
  ext u v
  by_cases h : p = q <;> simp [block_apply,Matrix.one_apply,h]

lemma s_trace : A.trace = ∑ k, (slice cut A k k).trace :=
  (hat_trace cut A).symm.trans (block_trace (hat cut A))

end ChargeLimit.Screening
