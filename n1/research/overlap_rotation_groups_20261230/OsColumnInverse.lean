import OsColumn

/-!
# The first column and its Hermitian pairing with the second column recover every matrix
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem first_pair {a b c d : ℂ} (p : columnNorm a c ≠ 0) (e : a*d - b*c = 1) :
    (a * (conj a * b + conj c * d) - conj c) / columnNorm a c = b := by
  apply (div_eq_iff p).mpr
  unfold columnNorm
  linear_combination conj c * e

theorem second_pair {a b c d : ℂ} (p : columnNorm a c ≠ 0) (e : a*d - b*c = 1) :
    (c * (conj a * b + conj c * d) + conj a) / columnNorm a c = d := by
  apply (div_eq_iff p).mpr
  unfold columnNorm
  linear_combination -(conj a) * e

theorem complete_encode (A : SL2) : completeColumn (encode A) = A := by
  have p : columnNorm (A.val 0 0) (A.val 1 0) ≠ 0 := column_norm_ne (encode A).property
  have e := A.property
  rw [Matrix.det_fin_two] at e
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact first_pair p e
  · rfl
  · exact second_pair p e

theorem encode_complete (z : available) : encode (completeColumn z) = z := by
  obtain ⟨⟨a,c,q⟩,e⟩ := z
  have p : columnNorm a c ≠ 0 := column_norm_ne e
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change conj a * ((a*q-conj c)/columnNorm a c) +
    conj c * ((c*q+conj a)/columnNorm a c) = q
  field_simp
  unfold columnNorm
  ring

#print axioms OsReflection.first_pair
#print axioms OsReflection.second_pair
#print axioms OsReflection.complete_encode
#print axioms OsReflection.encode_complete
end OsReflection
