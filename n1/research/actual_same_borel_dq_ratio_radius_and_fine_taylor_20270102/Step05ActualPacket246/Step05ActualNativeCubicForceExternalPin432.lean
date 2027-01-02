import Step05ActualNativeTensorForcePinPrice432

/-! Genuine exterior pin in either remaining numbered cubic-force slot.
Reanchor at internal slot using the same triangle price, and retain
the exact fixed exterior pin in each of the three internal placements.
No volume factor and no distinct-label assumption. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R I X:Type}[Fintype R][Fintype I][DecidableEq I][PseudoMetricSpace X]

theorem rawTopNativeCubicForceExternalPinnedPrice432(r0:R→X)(i0:I→X)(ρ:ℝ)(hρ:0≤ρ)
    (T:R→(Fin 3→I)→ℝ)(B:ℝ)
    (hPin:∀s:Fin 3,∀i:I,rawTopNativePinnedTensorMass432 r0 i0 (4*ρ) T s i≤B)(a:I)(left:Bool):
    (∑r:R,∑i:I,∑k:I,
      |rawTopNativeCubicPinnedForceTensor432 T r i (if left then a else k) (if left then k else a)| *
        (Real.exp (ρ*dist (i0 i) (i0 (if left then a else k)))*
          Real.exp (ρ*dist (i0 i) (i0 (if left then k else a)))))≤3*B:=by
  classical
  let ins:=fun (s:Fin 3)(i k:I)=>rawTopNativeCubicForceInsert432 s i (if left then a else k) (if left then k else a)
  let t:=fun s:Fin 3=>s.succAbove (if left then 0 else 1)
  have hW(s:Fin 3)(r:R)(i k:I):
      Real.exp (ρ*dist (i0 i) (i0 (if left then a else k)))*
        Real.exp (ρ*dist (i0 i) (i0 (if left then k else a)))≤
      ∏u:Fin 3,Real.exp ((4*ρ)*dist (r0 r) (i0 (ins s i k u))) :=by
    have hh:=rawTopNativePinnedRootWeight432 (fun u=>i0 (ins s i k u)) (r0 r) s ρ hρ
    have ho:ins s i k s=i:=rawTopNativeCubicForceInsertOwn432 _ _ _ _
    rw [ho] at hh
    change (∏u:Fin 3,(fun l:I=>Real.exp (ρ*dist (i0 i) (i0 l))) (ins s i k u))≤
      ∏u:Fin 3,Real.exp (((3:ℝ)+1)*ρ*dist (r0 r) (i0 (ins s i k u))) at hh
    unfold ins at hh
    rw [rawTopNativeCubicForceInsertProd432 s i (if left then a else k) (if left then k else a) (fun l:I=>Real.exp (ρ*dist (i0 i) (i0 l)))] at hh
    have hleft:Real.exp (ρ*dist (i0 i) (i0 i))=1:=by rw [dist_self,mul_zero,Real.exp_zero]
    rw [hleft,one_mul] at hh
    have hfour:(3:ℝ)+1=4:=by norm_num
    rw [hfour] at hh
    exact hh
  let W:=fun r s i k=>rawTopNativeTensorRootWeight432 r0 i0 (4*ρ) T r (ins s i k)
  have hMap(s:Fin 3):Function.Injective (fun p:I×I=>ins s p.1 p.2):=by
    intro p q hp
    apply Prod.ext
    · have h:=congrFun hp s
      simpa [ins,rawTopNativeCubicForceInsertOwn432] using h
    · have h:=congrFun hp (s.succAbove (if left then 1 else 0))
      cases left <;> simpa [ins,rawTopNativeCubicForceInsert432,Fin.insertNth_apply_succAbove] using h
  have hFixed(s:Fin 3)(i k:I):ins s i k (t s)=a:=by
    cases left <;>simp [ins,t,rawTopNativeCubicForceInsert432,Fin.insertNth_apply_succAbove]
  have hp(r:R)(s:Fin 3):∑i:I,∑k:I,W r s i k≤
      ∑v:Fin 3→I,if v (t s)=a then rawTopNativeTensorRootWeight432 r0 i0 (4*ρ) T r v else 0:=by
    have he:(∑i:I,∑k:I,W r s i k)=∑p:I×I,W r s p.1 p.2:=
      (Fintype.sum_prod_type (fun p:I×I=>W r s p.1 p.2)).symm
    rw [he,←Finset.sum_filter]
    change (∑p:I×I,rawTopNativeTensorRootWeight432 r0 i0 (4*ρ) T r (ins s p.1 p.2))≤_
    rw [←Finset.sum_image (f:=fun q=>rawTopNativeTensorRootWeight432 r0 i0 (4*ρ) T r q) (s:=Finset.univ) (hMap s).injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>by unfold rawTopNativeTensorRootWeight432;positivity)
    intro q hq
    obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hFixed s p.1 p.2⟩
  unfold rawTopNativeCubicPinnedForceTensor432
  calc
    _≤∑r:R,∑i:I,∑k:I,∑s:Fin 3,W r s i k:=by
      apply Finset.sum_le_sum;intro r _
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum;intro k _
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (by positivity)).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum;intro s _
      unfold W rawTopNativeTensorRootWeight432
      exact mul_le_mul_of_nonneg_left (hW s r i k) (abs_nonneg _)
    _=∑s:Fin 3,∑r:R,∑i:I,∑k:I,W r s i k:=by
      calc
        _=∑r:R,∑i:I,∑s:Fin 3,∑k:I,W r s i k:=Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>Finset.sum_comm))
        _=∑r:R,∑s:Fin 3,∑i:I,∑k:I,W r s i k:=Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
        _=_:=Finset.sum_comm
    _≤∑s:Fin 3,rawTopNativePinnedTensorMass432 r0 i0 (4*ρ) T (t s) a:=by
      apply Finset.sum_le_sum;intro s _
      exact Finset.sum_le_sum (fun r _=>hp r s)
    _≤∑s:Fin 3,B:=Finset.sum_le_sum (fun s _=>hPin (t s) a)
    _=_:=by simp [nsmul_eq_mul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCubicForceExternalPinnedPrice432
