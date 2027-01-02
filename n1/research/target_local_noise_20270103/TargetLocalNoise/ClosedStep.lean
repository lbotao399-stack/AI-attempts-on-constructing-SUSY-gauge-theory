import TargetLocalNoise.Boundary

/-! The integral of each multilinear sample derivative extends the interior operator continuously. This also determines its derivative at every boundary point relative to the closed domain. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {U : Set E} {F : Ω → E → Y} {b : Ω → ℝ}
theorem ClosedControl.integral_continuous (h : ClosedControl μ U F b)
    {k : ℕ} (hk : k ≤ 6) :
    ContinuousOn (fun x => ∫ w, iteratedFDeriv ℝ k (F w) x ∂μ) (closure U) := by
  intro x hx
  have hm := self_mem_nhdsWithin (a:=x) (s:=closure U)
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun y w => iteratedFDeriv ℝ k (F w) y) b
    (mem_of_superset hm fun _ hy => h.measured hk hy)
    (mem_of_superset hm fun y hy => h.control.mono fun _ hw => hw k hk y hy)
    h.weight ?_
  filter_upwards [h.through] with w hw
  exact ((hw x hx).continuousAt_iteratedFDeriv (k:=k)
    (by exact_mod_cast hk)).continuousWithinAt

theorem ClosedControl.within (h : ClosedControl μ U F b) {k : ℕ} (hk : k < 6)
    {x : E} (hx : x ∈ closure U) [CompleteSpace Y] :
    HasFDerivWithinAt (fun y => ∫ w, iteratedFDeriv ℝ k (F w) y ∂μ)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) Y)
        (∫ w, iteratedFDeriv ℝ (k+1) (F w) x ∂μ)) (closure U) x := by
  let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) Y
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun _ hy => (h.step hk hy).differentiableAt.differentiableWithinAt)
    h.cvx h.domain (fun y hy => (h.integral_continuous hk.le y hy).mono subset_closure)
  refine (L.continuous.continuousAt.tendsto.comp
    ((h.integral_continuous hk x hx).mono subset_closure).tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [(h.step hk hz).fderiv,Function.comp_apply]
  exact (LinearIsometry.integral_comp_comm (𝕜:=ℝ) (μ:=μ)
    (F:=E →L[ℝ] (E [×k]→L[ℝ] Y)) L.toLinearIsometry
    (fun w => iteratedFDeriv ℝ (k+1) (F w) z)).symm

end
end TargetLocalNoise

#print axioms TargetLocalNoise.ClosedControl.integral_continuous
#print axioms TargetLocalNoise.ClosedControl.within
