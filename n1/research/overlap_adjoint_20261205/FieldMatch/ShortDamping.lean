import ShortSpan

/-! # Vacuum growth of the actual subtraction from the two real comparisons -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose Continuum

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {w : Momentum} {r : ℝ}

variable {J : JointSpectrum H} {Ω : H} {X Y : ℝ → ℝ → H →L[ℂ] H}
    {C N A p : ℝ} {n : ℕ}

def shortScale (N t : ℝ) : ℂ := Real.exp (-(N+1)*t)

omit [CompleteSpace H] in
theorem short_scaled_limit {v : ℝ → H} {M R : ℝ} (h : R < N+1)
    (bound : ∀ᶠ t in atTop, ‖v t‖ ≤ M * Real.exp (R*t)) :
    Tendsto (fun t => shortScale N t • v t) atTop (𝓝 0) := by
  have k := (trace_exponential (show -(N+1)+R < 0 by linarith)).const_mul M
  rw [mul_zero] at k
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [bound] with t ht
  rw [norm_smul,shortScale,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans_eq ?_
  rw [add_mul,Real.exp_add,mul_left_comm]

omit [CompleteSpace H] in
theorem short_background (Ω : H) (h : heatGrowth X C N n) (K : ℝ) (hk : 1 ≤ K) :
    Tendsto (fun t => shortScale N t • X t K Ω) atTop (𝓝 0) := by
  apply short_scaled_limit (M:=C*K^n*‖Ω‖) (R:=N) (by linarith)
  filter_upwards [h.2] with t ht
  exact ((X t K).le_opNorm Ω).trans
    ((mul_le_mul_of_nonneg_right (ht K hk) (norm_nonneg Ω)).trans_eq (by ring))

omit [CompleteSpace H] in
theorem short_residual (hN : 0 ≤ N) (hp : 0 < p) (ha : 0 ≤ A)
    (hg : J.cut 0 Ω = Ω) (hc : heatCompatible J X) (h : heatBound J Ω X A p)
    (K : ℝ) (hk : 1 ≤ K) :
    Tendsto (fun t => shortScale N t • X t K Ω) atTop (𝓝 0) := by
  apply short_scaled_limit (M:=Real.exp K*A) (R:=-p) (by linarith)
  filter_upwards [heat_vacuum_bound hg hc h,eventually_ge_atTop 0] with t ht ht₀
  rw [mul_assoc]
  refine (ht K hk).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
  exact mul_le_of_le_one_left (zero_le_one.trans hk) (Real.exp_le_one_iff.mpr (by linarith))

omit [CompleteSpace H] in
theorem short_vacuum_growth (hN : 0 ≤ N) (hp : 0 < p) (ha : 0 ≤ A)
    (hg : J.cut 0 Ω = Ω) (hx : heatGrowth X C N n)
    (hc : heatCompatible J (X - Y)) (h : heatBound J Ω (X - Y) A p)
    (K : ℝ) (hk : 1 ≤ K) :
    Tendsto (fun t => shortScale N t • Y t K Ω) atTop (𝓝 0) := by
  have q := (short_background Ω hx K hk).sub (short_residual hN hp ha hg hc h K hk)
  simpa only [Pi.sub_apply,ContinuousLinearMap.sub_apply,smul_sub,sub_sub_cancel,sub_zero] using q

#print axioms XuGap.EnergyUnits.short_scaled_limit
#print axioms XuGap.EnergyUnits.short_background
#print axioms XuGap.EnergyUnits.short_residual
#print axioms XuGap.EnergyUnits.short_vacuum_growth

end EnergyUnits
end XuGap
