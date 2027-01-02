import Step05ActualNativeTensorPinnedSubstitution432

/-! Complete finite linear combination of actual numbered local
tensors. Root and pin mass use the literal coefficient absolute
values; no root count. Used for true signed channel average and
fixed Wilson/ell/prior coefficient terms. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R I X Z:Type}[Fintype R][Fintype I][Fintype Z][DecidableEq I][PseudoMetricSpace X]
variable {k:ℕ}
def rawTopNativeTensorFiniteCombination432(c:Z→ℝ)(T:Z→R→(Fin k→I)→ℝ)(r:R)(q:Fin k→I):ℝ:=
  ∑z:Z,c z*T z r q

theorem rawTopNativeTensorFiniteCombinationRootCap432(r0:R→X)(i0:I→X)(ρ:ℝ)
    (c:Z→ℝ)(T:Z→R→(Fin k→I)→ℝ)(B:Z→ℝ)
    (h:∀z r,∑q:Fin k→I,rawTopNativeTensorRootWeight432 r0 i0 ρ (T z) r q≤B z)(r:R):
    (∑q:Fin k→I,rawTopNativeTensorRootWeight432 r0 i0 ρ (rawTopNativeTensorFiniteCombination432 c T) r q)≤
      ∑z:Z,|c z| *B z:=by
  classical
  unfold rawTopNativeTensorRootWeight432 rawTopNativeTensorFiniteCombination432
  calc
    _≤∑q:Fin k→I,∑z:Z,|c z| *(|T z r q| *∏t:Fin k,Real.exp (ρ*dist (r0 r) (i0 (q t)))):=by
      apply Finset.sum_le_sum
      intro q _
      calc
        _≤(∑z:Z,|c z*T z r q|)*∏t:Fin k,Real.exp (ρ*dist (r0 r) (i0 (q t))):=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..)
            (Finset.prod_nonneg fun _ _=>Real.exp_nonneg _)
        _=_:=by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro z _
          rw [abs_mul,mul_assoc]
    _=∑z:Z,|c z| *(∑q:Fin k→I,rawTopNativeTensorRootWeight432 r0 i0 ρ (T z) r q):=by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum,rawTopNativeTensorRootWeight432]
    _≤_:=Finset.sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (h z r) (abs_nonneg _)

theorem rawTopNativeTensorFiniteCombinationPinnedCap432(r0:R→X)(i0:I→X)(ρ:ℝ)
    (c:Z→ℝ)(T:Z→R→(Fin k→I)→ℝ)(B:Z→ℝ)
    (h:∀z s i,rawTopNativePinnedTensorMass432 r0 i0 ρ (T z) s i≤B z)(s:Fin k)(i:I):
    rawTopNativePinnedTensorMass432 r0 i0 ρ (rawTopNativeTensorFiniteCombination432 c T) s i≤
      ∑z:Z,|c z| *B z:=by
  classical
  unfold rawTopNativePinnedTensorMass432 rawTopNativeTensorRootWeight432 rawTopNativeTensorFiniteCombination432
  calc
    _≤∑r:R,∑q:Fin k→I,∑z:Z,|c z| *(if q s=i then |T z r q| *∏t:Fin k,Real.exp (ρ*dist (r0 r) (i0 (q t))) else 0):=by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro q _
      by_cases hq:q s=i
      · simp only [hq,if_true]
        calc
          _≤(∑z:Z,|c z*T z r q|)*∏t:Fin k,Real.exp (ρ*dist (r0 r) (i0 (q t))):=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..)
              (Finset.prod_nonneg fun _ _=>Real.exp_nonneg _)
          _=_:=by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro z _
            rw [abs_mul,mul_assoc]
      · simp [hq]
    _=∑z:Z,|c z| *(rawTopNativePinnedTensorMass432 r0 i0 ρ (T z) s i):=by
      have he(r:R):(∑q:Fin k→I,∑z:Z,|c z| *(if q s=i then |T z r q| *∏t:Fin k,Real.exp (ρ*dist (r0 r) (i0 (q t))) else 0))=
        ∑z:Z,∑q:Fin k→I,|c z| *(if q s=i then |T z r q| *∏t:Fin k,Real.exp (ρ*dist (r0 r) (i0 (q t))) else 0):=Finset.sum_comm
      simp_rw [he]
      rw [Finset.sum_comm]
      unfold rawTopNativePinnedTensorMass432 rawTopNativeTensorRootWeight432
      simp_rw [Finset.mul_sum]
    _≤_:=Finset.sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (h z s i) (abs_nonneg _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorFiniteCombinationRootCap432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorFiniteCombinationPinnedCap432
