import ActualHistoryC3QuadraticCore432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
theorem actualOldFineComplementVecNormBound432 {I K:Type}[Fintype I][Fintype K]
    (A:Matrix I K ℂ)(v:K→ℂ)(C:ℝ)(hC:0≤C)(hA:∀i j,‖A i j‖≤C):
    actualHistVecNormSq432 (A*ᵥv)≤
      (Fintype.card I:ℝ)*((Fintype.card K:ℝ)*C)^2*actualHistVecNormSq432 v:=by
  let r:=Real.sqrt (actualHistVecNormSq432 v)
  have hr:0≤r:=Real.sqrt_nonneg _
  have hv (i:K):‖v i‖≤r:=by
    apply (Real.le_sqrt (norm_nonneg _) (actualHistVecNormSqNonneg432 v)).mpr
    exact Finset.single_le_sum (f:=fun j:K=>‖v j‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  have h(i:I):‖(A*ᵥv) i‖≤(Fintype.card K:ℝ)*C*r:=by
    rw [Matrix.mulVec, dotProduct]
    calc
      _≤∑k:K,‖A i k*v k‖:=norm_sum_le _ _
      _≤∑k:K,C*r:=Finset.sum_le_sum (fun k _=>by
        rw [norm_mul];exact mul_le_mul (hA i k) (hv k) (norm_nonneg _) hC)
      _=_:=by simp [nsmul_eq_mul,mul_assoc]
  unfold actualHistVecNormSq432
  calc
    _≤∑i:I,((Fintype.card K:ℝ)*C*r)^2:=
      Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (h i) _)
    _=(Fintype.card I:ℝ)*((Fintype.card K:ℝ)*C)^2*r^2:=by simp [nsmul_eq_mul];ring
    _=_:=by rw [show r^2=actualHistVecNormSq432 v from Real.sq_sqrt (actualHistVecNormSqNonneg432 v)];rfl
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementVecNormBound432
