import ChargeLimit.APAlgebra

/-! Momentum-diagonal operators and the collapsed intermediate sums. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}

def Diagonal (cut : Lattice N) (A : FieldOp N) (a : Lattice N → Block) :=
  ∀ p q, slice cut A p q = if p = q then a q else 0

variable {a b : Lattice N → Block} {A B : FieldOp N}

lemma Diagonal.of_hat (h : hat cut A = Screening.diag a) : Diagonal cut A a := by
  intro p q
  rw [slice,h,Screening.diag,band_eq,id_eq]

lemma Diagonal.at_eq (h : Diagonal cut A a) (p : Lattice N) :
    slice cut A p p = a p := by rw [h p p,if_pos rfl]

lemma Diagonal.left_mul (h : Diagonal cut A a) (B : FieldOp N) (p q : Lattice N) :
    slice cut (A * B) p q = a p * slice cut B p q := by
  rw [s_mul]
  simp only [h _ _,ite_mul,Matrix.zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

lemma Diagonal.right_mul (h : Diagonal cut A a) (B : FieldOp N) (p q : Lattice N) :
    slice cut (B * A) p q = slice cut B p q * a q := by
  rw [s_mul]
  simp only [h _ _,mul_ite,Matrix.mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma Diagonal.mul (h : Diagonal cut A a) (j : Diagonal cut B b) :
    Diagonal cut (A * B) (fun q => a q * b q) := by
  intro p q
  rw [h.left_mul,j p q]
  by_cases he : p = q <;> simp [he]

lemma by_slices (cut : Lattice N) (h : ∀ p q, slice cut A p q = slice cut B p q) :
    A = B := by
  have he : hat cut A = hat cut B := Screening.ext h
  have hh := congrArg (fun M => fourier cut * M * back cut) he
  simpa only [hat,mul_assoc,← mul_assoc (fourier cut) (back cut),right,Matrix.one_mul,
    Matrix.mul_one] using hh

end ChargeLimit.Screening
