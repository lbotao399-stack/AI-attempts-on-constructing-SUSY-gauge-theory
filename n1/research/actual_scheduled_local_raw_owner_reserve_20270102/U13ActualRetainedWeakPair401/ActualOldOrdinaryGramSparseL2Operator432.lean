import ActualOldOrdinaryGramL2Dot432
/-! Dimension-free operator cap for disjoint-support rows and
their literal transpose. This is the true alias AF / AGᵀ shape. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix Complex
open scoped BigOperators Matrix.Norms.L2Operator ComplexConjugate
set_option maxHeartbeats 1500000
variable {I J:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
theorem actualOldOrdinaryGramOperatorFromVec432(A:Matrix I J ℂ)(C:ℝ)(hC:0≤C)
    (h:∀x:J→ℂ,actualOldOrdinaryGramL2Vec432 (A*ᵥ x)≤C*actualOldOrdinaryGramL2Vec432 x):
    ‖A‖≤C:=by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  exact h (EuclideanSpace.equiv J ℂ x)

def actualOldOrdinaryGramSparseMap432(f:J→Option I)(w:J→ℂ):Matrix I J ℂ:=
  fun i j=>if f j=some i then w j else 0

theorem actualOldOrdinaryGramSparseForward432(f:J→Option I)(w:J→ℂ)(C:ℝ)
    (hC:0≤C)(hrow:∀i:I,∑j∈Finset.univ.filter (fun j=>f j=some i),‖w j‖^2≤C^2):
    ‖actualOldOrdinaryGramSparseMap432 f w‖≤C:=by
  apply actualOldOrdinaryGramOperatorFromVec432 _ C hC
  intro x
  let Y:=actualOldOrdinaryGramSparseMap432 f w*ᵥ x
  have hr(i:I):‖Y i‖^2≤C^2*(∑j∈Finset.univ.filter (fun j=>f j=some i),‖x j‖^2):=by
    have he:Y i=∑j∈Finset.univ.filter (fun j=>f j=some i),w j*x j:=by
      simp [Y,Matrix.mulVec,dotProduct,actualOldOrdinaryGramSparseMap432,Finset.sum_filter,ite_mul]
    rw [he]
    let S:=Finset.univ.filter (fun j=>f j=some i)
    have hn:‖∑j∈S,w j*x j‖≤ Real.sqrt (∑j∈S,‖w j‖^2)*Real.sqrt (∑j∈S,‖x j‖^2):=by
      calc
        _≤∑j∈S,‖w j*x j‖:=norm_sum_le _ _
        _=∑j∈S,‖w j‖*‖x j‖:=by simp_rw [norm_mul]
        _≤_:=Real.sum_mul_le_sqrt_mul_sqrt S _ _
    have hW:0≤∑j∈S,‖w j‖^2:=by positivity
    have hX:0≤∑j∈S,‖x j‖^2:=by positivity
    have hsq:=pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [mul_pow,Real.sq_sqrt hW,Real.sq_sqrt hX] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right (hrow i) hX)
  have hpart:(∑i:I,∑j∈Finset.univ.filter (fun j=>f j=some i),‖x j‖^2)≤∑j:J,‖x j‖^2:=by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum;intro j _
    cases hf:f j with
    | none=>simp [hf]
    | some a=>simp [hf]
  have hsq:actualOldOrdinaryGramL2Vec432 Y^2≤(C*actualOldOrdinaryGramL2Vec432 x)^2:=by
    rw [actualOldOrdinaryGramL2VecSq432,mul_pow,actualOldOrdinaryGramL2VecSq432]
    calc
      _≤∑i:I,C^2*(∑j∈Finset.univ.filter (fun j=>f j=some i),‖x j‖^2):=Finset.sum_le_sum fun i _=>hr i
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left hpart (sq_nonneg _)
  exact (by nlinarith [actualOldOrdinaryGramL2VecNonneg432 Y,actualOldOrdinaryGramL2VecNonneg432 x,mul_nonneg hC (actualOldOrdinaryGramL2VecNonneg432 x)] :
    actualOldOrdinaryGramL2Vec432 Y≤C*actualOldOrdinaryGramL2Vec432 x)
theorem actualOldOrdinaryGramSparseTranspose432(f:J→Option I)(w:J→ℂ)(C:ℝ)
    (hC:0≤C)(hrow:∀i:I,∑j∈Finset.univ.filter (fun j=>f j=some i),‖w j‖^2≤C^2):
    ‖(actualOldOrdinaryGramSparseMap432 f w)ᵀ‖≤C:=by
  let B:=actualOldOrdinaryGramSparseMap432 f (fun j=>conj (w j))
  have he:Bᴴ=(actualOldOrdinaryGramSparseMap432 f w)ᵀ:=by
    ext j i
    change conj (if f j=some i then conj (w j) else 0)=(if f j=some i then w j else 0)
    by_cases h:f j=some i <;> simp [h]
  rw [←he,Matrix.l2_opNorm_conjTranspose]
  apply actualOldOrdinaryGramSparseForward432 _ _ C hC
  intro i
  simpa only [Complex.norm_conj] using hrow i
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramOperatorFromVec432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramSparseForward432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramSparseTranspose432
