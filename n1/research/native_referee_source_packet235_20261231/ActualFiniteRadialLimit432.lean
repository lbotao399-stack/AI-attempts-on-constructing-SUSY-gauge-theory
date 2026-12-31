import ActualRadialLimitLite432

/-! Exact simultaneous finite angular coefficient limits. Current
conservation holds after the literal gamma/curvature sum, not for
each individual spin/plane coefficient; take a common shrinking
radius and compare the summed error before imposing constancy. -/
namespace ActualRadialTaylorLite432
open MeasureTheory Filter
open scoped BigOperators
noncomputable section

theorem finite_common_radius {I:Type*} [Fintype I] [Nonempty I]
    (d:I→ℝ) (hd:∀ i,0<d i) (r0:ℝ) (hr0:0<r0) :
    ∃ r>0,r<r0 ∧ ∀ i,r<d i := by
  classical
  let δ := Finset.univ.inf' Finset.univ_nonempty (fun i=>d i)
  have hδ:0<δ := by
    unfold δ
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hd i
  refine ⟨min δ r0/2,by positivity,?_,?_⟩
  · linarith [min_le_right δ r0]
  · intro i
    have h := Finset.inf'_le (s:=(Finset.univ:Finset I)) (fun i=>d i) (Finset.mem_univ i)
    linarith [min_le_left δ r0]

theorem finite_curvature_local_exact {I:Type*} [Fintype I] [Nonempty I]
    {x:E4} (f:I→E4→ℂ) (D:I→E4→L[ℝ]ℂ) (hf:∀ i,HasFDerivAt (f i) (D i) x)
    (W:I→E4→ℂ) (hW:∀ i,Integrable (W i))
    (R r0:ℝ) (hR:0<R) (hr0:0<r0) (hs:∀ i u,W i u≠0→‖u‖≤R)
    (hzero:∀ i,(∫ u:E4,W i u)=0)
    (hD:∀ i,Integrable (fun u:E4=>W i u*D i u))
    (hF:∀ i r,0<r→r<r0→Integrable (fun u:E4=>W i u*f i (x+r•u)))
    (value:ℂ)
    (H:∀ r>0,r<r0→value=∑ i, (∫ u:E4,W i u*f i (x+r•u))/(r:ℂ)) :
    value=∑ i,∫ u:E4,W i u*D i u := by
  apply exact_of_small_error _ _ (R*∑ i,∫ u:E4,‖W i u‖) (by positivity)
  intro ε hε
  choose δ hδ hest using fun i=>weighted_taylor_error (hf i) (W i) (hW i) R ε hR hε (hs i)
  obtain ⟨r,hr,hrr0,hrδ⟩ := finite_common_radius δ hδ r0 hr0
  have he (i:I) :
      (∫ u:E4,W i u*((f i (x+r•u)-f i x)/(r:ℂ)-D i u))=
      (∫ u:E4,W i u*f i (x+r•u))/(r:ℂ)-(∫ u:E4,W i u*D i u) := by
    have hF' := hF i r hr hrr0
    have hc := (hW i).mul_const (f i x)
    simp_rw [mul_sub,sub_div,mul_sub,mul_div_assoc]
    rw [integral_sub ((hF'.div_const _).sub (hc.div_const _)) (hD i),
      integral_sub (hF'.div_const _) (hc.div_const _),
      integral_div,integral_div,integral_mul_const,hzero,zero_mul,zero_div,sub_zero]
  rw [H r hr hrr0,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i,‖(∫ u:E4,W i u*f i (x+r•u))/(r:ℂ)-(∫ u:E4,W i u*D i u)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, ε*R*(∫ u:E4,‖W i u‖) := Finset.sum_le_sum (fun i _=>by
      rw [←he i]
      exact hest i r hr (hrδ i))
    _ = _ := by rw [←Finset.mul_sum]; ring

end
end ActualRadialTaylorLite432

#print axioms ActualRadialTaylorLite432.finite_common_radius
#print axioms ActualRadialTaylorLite432.finite_curvature_local_exact

namespace ActualRadialTaylorLite432
open MeasureTheory Filter
open scoped BigOperators
noncomputable section

theorem finite_spinor_local_exact {I:Type*} [Fintype I] [Nonempty I]
    {x:E4} (f:I→E4→ℂ) (hf:∀ i,ContinuousAt (f i) x)
    (W:I→E4→ℂ) (hW:∀ i,Integrable (W i))
    (R r0:ℝ) (hR:0<R) (hr0:0<r0) (hs:∀ i u,W i u≠0→‖u‖≤R)
    (hF:∀ i r,0<r→r<r0→Integrable (fun u:E4=>W i u*f i (x+r•u)))
    (value:ℂ) (H:∀ r>0,r<r0→value=∑ i,∫ u:E4,W i u*f i (x+r•u)) :
    value=∑ i,(∫ u:E4,W i u)*f i x := by
  apply exact_of_small_error _ _ (∑ i,∫ u:E4,‖W i u‖) (by positivity)
  intro ε hε
  choose δ hδ hest using fun i=>local_continuity_uniform (hf i) R ε hR hε
  obtain ⟨r,hr,hrr0,hrδ⟩ := finite_common_radius δ hδ r0 hr0
  have he (i:I) :
      ‖(∫ u:E4,W i u*f i (x+r•u))-(∫ u:E4,W i u)*f i x‖≤
        ε*(∫ u:E4,‖W i u‖) := by
    rw [←integral_mul_const,←integral_sub (hF i r hr hrr0) ((hW i).mul_const _)]
    simp_rw [←mul_sub]
    calc
      _ ≤ ∫ u:E4,ε*‖W i u‖ := by
        apply norm_integral_le_of_norm_le ((hW i).norm.const_mul ε)
        filter_upwards [] with u
        by_cases hu:W i u=0
        · simp [hu]
        rw [norm_mul,mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hest i r hr (hrδ i) u (hs i u hu)) (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  rw [H r hr hrr0,←Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _=>he i).trans_eq
    (Finset.mul_sum _ _ _).symm)

end
end ActualRadialTaylorLite432

#print axioms ActualRadialTaylorLite432.finite_spinor_local_exact
