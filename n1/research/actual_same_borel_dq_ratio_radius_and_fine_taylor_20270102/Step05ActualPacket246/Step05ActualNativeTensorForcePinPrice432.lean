import Step05ActualNativeCubicForceInsertReindex432
import Step05ActualNativePinnedRootWeight432

/-! Original cubic force has one internal pinned actual joint slot
and two remaining numbered external slots. Reanchor at that
internal physical slot using true triangle inequality; preserve
three force insertions separately, no per-root volume factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R I X:Type}[Fintype R][Fintype I][DecidableEq I][PseudoMetricSpace X]

theorem rawTopNativeCubicForceInnerPinnedPrice432(r0:R→X)(i0:I→X)(ρ:ℝ)(hρ:0≤ρ)
    (T:R→(Fin 3→I)→ℝ)(B:ℝ)
    (hPin:∀s:Fin 3,∀i:I,rawTopNativePinnedTensorMass432 r0 i0 (4*ρ) T s i≤B)(i:I):
    (∑r:R,∑j:I,∑k:I,|rawTopNativeCubicPinnedForceTensor432 T r i j k| *
      (Real.exp (ρ*dist (i0 i) (i0 j))*Real.exp (ρ*dist (i0 i) (i0 k))))≤3*B:=by
  classical
  unfold rawTopNativeCubicPinnedForceTensor432
  have hWeight(s:Fin 3)(r:R)(j k:I):
      (Real.exp (ρ*dist (i0 i) (i0 j))*Real.exp (ρ*dist (i0 i) (i0 k)))≤
      ∏t:Fin 3,Real.exp ((4*ρ)*dist (r0 r) (i0 (rawTopNativeCubicForceInsert432 s i j k t))):=by
    have h:=rawTopNativePinnedRootWeight432 (fun t=>i0 (rawTopNativeCubicForceInsert432 s i j k t)) (r0 r) s ρ hρ
    rw [rawTopNativeCubicForceInsertOwn432] at h
    change (∏t:Fin 3,(fun l:I=>Real.exp (ρ*dist (i0 i) (i0 l))) (rawTopNativeCubicForceInsert432 s i j k t))≤
      ∏t:Fin 3,Real.exp (((3:ℝ)+1)*ρ*dist (r0 r) (i0 (rawTopNativeCubicForceInsert432 s i j k t))) at h
    rw [rawTopNativeCubicForceInsertProd432 s i j k (fun l:I=>Real.exp (ρ*dist (i0 i) (i0 l)))] at h
    have hleft:Real.exp (ρ*dist (i0 i) (i0 i))=1:=by rw [dist_self,mul_zero,Real.exp_zero]
    rw [hleft,one_mul] at h
    have hfour:(3:ℝ)+1=4:=by norm_num
    rw [hfour] at h
    exact h

  calc
    _≤∑r:R,∑j:I,∑k:I,∑s:Fin 3,rawTopNativeTensorRootWeight432 r0 i0 (4*ρ) T r
      (rawTopNativeCubicForceInsert432 s i j k):=by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (by positivity)).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro s _
      unfold rawTopNativeTensorRootWeight432
      exact mul_le_mul_of_nonneg_left (hWeight s r j k) (abs_nonneg _)
    _=∑s:Fin 3,rawTopNativePinnedTensorMass432 r0 i0 (4*ρ) T s i:=by
      let H:=fun (r:R)(j k:I)(s:Fin 3)=>rawTopNativeTensorRootWeight432 r0 i0 (4*ρ) T r
        (rawTopNativeCubicForceInsert432 s i j k)
      change (∑r:R,∑j:I,∑k:I,∑s:Fin 3,H r j k s)=_
      calc
        _=∑r:R,∑j:I,∑s:Fin 3,∑k:I,H r j k s:=Finset.sum_congr rfl (fun r _=>Finset.sum_congr rfl (fun j _=>Finset.sum_comm))
        _=∑r:R,∑s:Fin 3,∑j:I,∑k:I,H r j k s:=Finset.sum_congr rfl (fun r _=>Finset.sum_comm)
        _=∑s:Fin 3,∑r:R,∑j:I,∑k:I,H r j k s:=Finset.sum_comm
        _=_:=by
          apply Finset.sum_congr rfl;intro s _
          unfold rawTopNativePinnedTensorMass432
          apply Finset.sum_congr rfl;intro r _
          exact rawTopNativeCubicForceInsertSum432 s i (rawTopNativeTensorRootWeight432 r0 i0 (4*ρ) T r)
    _≤∑s:Fin 3,B:=Finset.sum_le_sum fun s _=>hPin s i
    _=_:=by simp [nsmul_eq_mul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCubicForceInnerPinnedPrice432
