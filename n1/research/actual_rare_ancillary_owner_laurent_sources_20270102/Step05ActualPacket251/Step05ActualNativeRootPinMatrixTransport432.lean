import Step05ActualNativeRootPinAlgebra432

/-! Moving the true root of a numbered tensor by a weighted physical
matrix: k external occurrences charge k times the root displacement.
The complete root and every external pin retain the same column cap. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
variable {R I J X:Type}[Fintype R][Fintype I][Fintype J][DecidableEq J][PseudoMetricSpace X]
variable {k:ℕ}

def rawTopNativeRootMatrixTransport432(T:I→(Fin k→J)→ℝ)(A:Matrix R I ℝ)(r:R)(q:Fin k→J):ℝ:=
  ∑i:I,A r i*T i q

theorem rawTopNativeRootPinMatrixTransport432(r0:R→X)(i0:I→X)(j0:J→X)(ρ:ℝ)(hρ:0≤ρ)
    (T:I→(Fin k→J)→ℝ)(A:Matrix R I ℝ)(B C:ℝ)
    (hT:rawTopNativeRootPinBound432 i0 j0 ρ T B)
    (hA:rawTopNativeRectCap432 r0 i0 (k*ρ) A C):
    rawTopNativeRootPinBound432 r0 j0 ρ (rawTopNativeRootMatrixTransport432 T A) (B*C):=by
  let W:=rawTopNativeTensorRootWeight432 i0 j0 ρ T
  let U:=rawTopNativeRectWeight432 r0 i0 (k*ρ) A
  have hU(r:R)(i:I):0≤U r i:=by unfold U rawTopNativeRectWeight432;positivity
  have hW(i:I)(q:Fin k→J):0≤W i q:=by unfold W rawTopNativeTensorRootWeight432;positivity
  have he(r:R)(q:Fin k→J):rawTopNativeTensorRootWeight432 r0 j0 ρ
      (rawTopNativeRootMatrixTransport432 T A) r q≤∑i:I,U r i*W i q:=by
    unfold rawTopNativeTensorRootWeight432 rawTopNativeRootMatrixTransport432
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (Finset.prod_nonneg fun _ _=>Real.exp_nonneg _)).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hD(t:Fin k):Real.exp (ρ*dist (r0 r) (j0 (q t)))≤
        Real.exp (ρ*dist (r0 r) (i0 i))*Real.exp (ρ*dist (i0 i) (j0 (q t))):=by
      rw [←Real.exp_add,←mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hρ)
    have hP:=Finset.prod_le_prod (fun t (_:t∈(Finset.univ:Finset (Fin k)))=>Real.exp_nonneg _) (fun t _=>hD t)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_nat_mul] at hP
    rw [show (k:ℝ)*(ρ*dist (r0 r) (i0 i))=(k:ℝ)*ρ*dist (r0 r) (i0 i) by ring] at hP
    rw [abs_mul]
    unfold U W rawTopNativeRectWeight432 rawTopNativeTensorRootWeight432
    have hh:=mul_le_mul_of_nonneg_left hP (mul_nonneg (abs_nonneg (A r i)) (abs_nonneg (T i q)))
    convert hh using 1 <;> ring
  refine ⟨mul_nonneg hT.1 hA.1,?_,?_⟩
  · intro r
    calc
      _≤∑q:Fin k→J,∑i:I,U r i*W i q:=Finset.sum_le_sum fun q _=>he r q
      _=∑i:I,U r i*(∑q:Fin k→J,W i q):=by rw [Finset.sum_comm];simp_rw [Finset.mul_sum]
      _≤∑i:I,U r i*B:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hT.2.1 i) (hU r i)
      _≤_:=by rw [←Finset.sum_mul,mul_comm B C];exact mul_le_mul_of_nonneg_right (hA.2.1 r) hT.1
  · intro s j
    unfold rawTopNativePinnedTensorMass432
    calc
      _≤∑r:R,∑q:Fin k→J,∑i:I,U r i*(if q s=j then W i q else 0):=by
        apply Finset.sum_le_sum;intro r _
        apply Finset.sum_le_sum;intro q _
        by_cases hq:q s=j
        · simpa only [if_pos hq] using he r q
        · simp [hq]
      _=∑i:I,∑q:Fin k→J,(∑r:R,U r i)*(if q s=j then W i q else 0):=by
        rw [show (∑r:R,∑q:Fin k→J,∑i:I,U r i*(if q s=j then W i q else 0))=
          ∑r:R,∑i:I,∑q:Fin k→J,U r i*(if q s=j then W i q else 0) from Finset.sum_congr rfl fun _ _=>Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro i _
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      _≤∑i:I,∑q:Fin k→J,C*(if q s=j then W i q else 0):=by
        apply Finset.sum_le_sum;intro i _
        apply Finset.sum_le_sum;intro q _
        exact mul_le_mul_of_nonneg_right (hA.2.2 i) (by split <;> simp_all [hW])
      _=C*(∑i:I,∑q:Fin k→J,if q s=j then W i q else 0):=by simp_rw [Finset.mul_sum]
      _≤_:=by rw [mul_comm B C];exact mul_le_mul_of_nonneg_left (hT.2.2 s j) hA.1
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRootPinMatrixTransport432
