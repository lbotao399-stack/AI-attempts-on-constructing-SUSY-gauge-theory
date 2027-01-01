import ActualPhysicalWeightedSchur432

/-! Finite physical occurrence matrix bank. Source/target maps
are actual labelled occurrences; absolute majorants are formed
BEFORE summing their signs. Row/column sums are true fibre
cardinalities, not a norm of the final signed vector. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix

def actualPhysicalOccurrenceMatrix432 {K R C:Type}[Fintype K]
    [DecidableEq R][DecidableEq C](src:K→R)(dst:K→C)(sgn:K→ℂ)(w:ℝ):Matrix R C ℂ:=
  fun r c=>(w:ℂ)*∑k:K,if src k=r ∧ dst k=c then sgn k else 0

def actualPhysicalOccurrenceMajorant432 {K R C:Type}[Fintype K]
    [DecidableEq R][DecidableEq C](src:K→R)(dst:K→C)(w:ℝ):Matrix R C ℝ:=
  fun r c=>w*∑k:K,if src k=r ∧ dst k=c then 1 else 0

theorem actualPhysicalOccurrenceMajorantBound432 {K R C:Type}[Fintype K]
    [DecidableEq R][DecidableEq C](src:K→R)(dst:K→C)(sgn:K→ℂ)(w:ℝ)
    (hw:0≤w)(hsgn:∀k,‖sgn k‖≤1)(r:R)(c:C):
    ‖actualPhysicalOccurrenceMatrix432 src dst sgn w r c‖≤actualPhysicalOccurrenceMajorant432 src dst w r c:=by
  unfold actualPhysicalOccurrenceMatrix432 actualPhysicalOccurrenceMajorant432
  rw [norm_mul,Complex.norm_real,abs_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  by_cases h:src k=r∧dst k=c <;> simp [h,hsgn k]

theorem actualPhysicalOccurrenceRowMass432 {K R C:Type}[Fintype K][Fintype C]
    [DecidableEq R][DecidableEq C](src:K→R)(dst:K→C)(w:ℝ)(r:R):
    (∑c:C,actualPhysicalOccurrenceMajorant432 src dst w r c)=
      w*(Fintype.card {k:K//src k=r}:ℝ):=by
  classical
  unfold actualPhysicalOccurrenceMajorant432
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  have he(k:K):(∑c:C,if src k=r∧dst k=c then (1:ℝ) else 0)=
      if src k=r then 1 else 0:=by
    by_cases h:src k=r
    · simp [h,Finset.sum_ite_eq']
    · simp [h]
  simp_rw [he,←Finset.sum_filter]
  simp [Fintype.card_subtype]

theorem actualPhysicalOccurrenceColMass432 {K R C:Type}[Fintype K][Fintype R]
    [DecidableEq R][DecidableEq C](src:K→R)(dst:K→C)(w:ℝ)(c:C):
    (∑r:R,actualPhysicalOccurrenceMajorant432 src dst w r c)=
      w*(Fintype.card {k:K//dst k=c}:ℝ):=by
  classical
  unfold actualPhysicalOccurrenceMajorant432
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  have he(k:K):(∑r:R,if src k=r∧dst k=c then (1:ℝ) else 0)=
      if dst k=c then 1 else 0:=by
    by_cases h:dst k=c
    · simp [h,Finset.sum_ite_eq']
    · simp [h]
  simp_rw [he,←Finset.sum_filter]
  simp [Fintype.card_subtype]

theorem actualPhysicalOccurrenceMatrixAction432 {K R C:Type}[Fintype K][Fintype C]
    [DecidableEq R][DecidableEq C](src:K→R)(dst:K→C)(sgn:K→ℂ)(w:ℝ)(u:C→ℂ)(r:R):
    (actualPhysicalOccurrenceMatrix432 src dst sgn w).mulVec u r=
      (w:ℂ)*∑k:K,if src k=r then sgn k*u (dst k) else 0:=by
  unfold actualPhysicalOccurrenceMatrix432 Matrix.mulVec dotProduct
  simp_rw [mul_assoc,←Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases h:src k=r
  · simp [h,ite_mul,Finset.sum_ite_eq']
  · simp [h]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalOccurrenceRowMass432
