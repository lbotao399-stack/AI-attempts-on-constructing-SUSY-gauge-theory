import WindowLog.Diagonal

/-! Absolute convergence of the scalar resolvent difference on the positive ray. Integrate the two terms together. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M a b q u : ℝ}

open Set

theorem log_limit (ha : 0 < a) :
    Tendsto (fun u => Real.log (1+u) - Real.log (a+u)) atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => a+u) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have e : Tendsto (fun u => 1+(1-a)/(a+u)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := 1-a)).div_atTop h)
  have l := e.log one_ne_zero
  rw [Real.log_one] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

def scalar (a u : ℝ) := (1+u)⁻¹ - (a+u)⁻¹

theorem scalar_integral (ha : 0 < a) :
    IntegrableOn (scalar a) (Ioi 0) ∧ (∫ u in Ioi 0, scalar a u) = Real.log a := by
  have d (u : ℝ) (hu : u ∈ Ici (0:ℝ)) :
      HasDerivAt (fun w => Real.log (1+w) - Real.log (a+w)) (scalar a u) u := by
    have h : 0 ≤ u := hu
    simpa only [one_div,scalar] using!
      (((hasDerivAt_id' u).const_add 1).log (by positivity)).sub
        (((hasDerivAt_id' u).const_add a).log (by positivity))
  have i : IntegrableOn (scalar a) (Ioi 0) := by
    rcases le_total 1 a with h | h
    · refine integrableOn_Ioi_deriv_of_nonneg' d (fun u hu => sub_nonneg.mpr ?_) (log_limit ha)
      have : 0 < u := hu
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
    refine integrableOn_Ioi_deriv_of_nonpos' d (fun u hu => sub_nonpos.mpr ?_) (log_limit ha)
    have : 0 < u := hu
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  exact ⟨i,by simpa using integral_Ioi_of_hasDerivAt_of_tendsto' d i (log_limit ha)⟩

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.log_limit
#print axioms XuGap.WindowLog.scalar
#print axioms XuGap.WindowLog.scalar_integral
