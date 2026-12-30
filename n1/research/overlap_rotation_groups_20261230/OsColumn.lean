import OsSimpleClaim

/-!
# First-column coordinates and completion to a determinant-one matrix
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


def available : Set (ℂ × ℂ × ℂ) := {z | z.1 ≠ 0 ∨ z.2.1 ≠ 0}

def columnNorm (a c : ℂ) : ℂ := a * conj a + c * conj c

theorem column_norm_ne {a c : ℂ} (p : a ≠ 0 ∨ c ≠ 0) : columnNorm a c ≠ 0 := by
  rw [columnNorm,Complex.mul_conj',Complex.mul_conj',← Complex.ofReal_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_add,Complex.ofReal_ne_zero]
  apply ne_of_gt
  rcases p with u|u
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr u)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr u))

def encode (A : SL2) : available :=
  ⟨(A.val 0 0,A.val 1 0,conj (A.val 0 0) * A.val 0 1 + conj (A.val 1 0) * A.val 1 1),by
    change A.val 0 0 ≠ 0 ∨ A.val 1 0 ≠ 0
    by_contra! h
    have d := A.property
    rw [Matrix.det_fin_two,h.1,h.2,zero_mul,mul_zero,sub_self] at d
    exact zero_ne_one d⟩

def completeColumn (z : available) : SL2 :=
  let a := z.val.1
  let c := z.val.2.1
  let q := z.val.2.2
  let d := columnNorm a c
  ⟨!![a,(a*q-conj c)/d;c,(c*q+conj a)/d],by
    have b : d ≠ 0 := column_norm_ne z.property
    rw [Matrix.det_fin_two]
    change a * ((c*q+conj a)/d) - (a*q-conj c)/d * c = 1
    field_simp
    unfold d columnNorm
    ring⟩

#print axioms OsReflection.available
#print axioms OsReflection.columnNorm
#print axioms OsReflection.column_norm_ne
#print axioms OsReflection.encode
#print axioms OsReflection.completeColumn
end OsReflection
