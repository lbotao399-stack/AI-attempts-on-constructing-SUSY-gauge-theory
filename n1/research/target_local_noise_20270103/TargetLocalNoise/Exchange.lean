import TargetLocalNoise.UnderIntegral

/-! All six iterated derivatives commute with the same integral. The next differential uses currying as a fixed real linear isometry. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {U : Set E} {F : Ω → E → Y} {b : Ω → ℝ}
variable [CompleteSpace Y]

theorem Dominated.exchange (h : Dominated μ U F b) {k : ℕ} (hk : k ≤ 6)
    {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ k (fun z => ∫ w, F w z ∂μ) x =
      ∫ w, iteratedFDeriv ℝ k (F w) x ∂μ := by
  induction k generalizing x with
  | zero =>
    exact ((continuousMultilinearCurryFin0 ℝ E Y).symm.toLinearIsometry.integral_comp_comm
      (μ:=μ) (fun w => F w x)).symm
  | succ k ih =>
    have he : (fun z => ∫ w, iteratedFDeriv ℝ k (F w) z ∂μ) =ᶠ[𝓝 x]
        iteratedFDeriv ℝ k (fun z => ∫ w, F w z ∂μ) :=
      mem_of_superset (h.domain.mem_nhds hx) fun _ hz => (ih (by omega) hz).symm
    have hf := ((h.step (k:=k) hk hx).congr_of_eventuallyEq he.symm).fderiv
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,hf]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) Y).symm
    exact (LinearIsometry.integral_comp_comm (𝕜:=ℝ) (μ:=μ) (F:=E [×(k+1)]→L[ℝ] Y) L.toLinearIsometry
      (fun w => fderiv ℝ (iteratedFDeriv ℝ k (F w)) x)).symm

theorem Dominated.norm_bound (h : Dominated μ U F b) {k : ℕ} (hk : k ≤ 6)
    {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ k (fun z => ∫ w, F w z ∂μ) x‖ ≤ ∫ w, b w ∂μ := by
  rw [h.exchange hk hx]
  exact norm_integral_le_of_norm_le h.weight (h.bound.mono fun _ hw => hw k hk x hx)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.Dominated.exchange
#print axioms TargetLocalNoise.Dominated.norm_bound
