import ProtectedIntegral.Actual

/-! Take R to be one thirty-second of the common noise scale. The closed rare support lies strictly inside the plateau of the principal profile. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open InteriorJets (fixed fixed_smooth finite_orders)
open FrozenLog (square square_scale)
open Filter Topology MeasureTheory
open WickJets (priced)
open ProtectedIntegral (cutoff charge charge_nn)
open scoped ContDiff
variable {R D A B : ℝ} {v : Fin 3 → ℝ} {N : ℕ}

def inner (R : ℝ) (v : Fin 3 → ℝ) := fixed 4 16 (R⁻¹ • v)

def rare (R : ℝ) (v : Fin 3 → ℝ) := fixed 1 2 (R⁻¹ • v)

theorem inner_range (R : ℝ) (v : Fin 3 → ℝ) : inner R v ∈ Set.Icc (0:ℝ) 1 :=
  Guarded.radial_range _ _ _

theorem rare_range (R : ℝ) (v : Fin 3 → ℝ) : rare R v ∈ Set.Icc (0:ℝ) 1 :=
  Guarded.radial_range _ _ _

theorem smooth_inner (R : ℝ) : ContDiff ℝ ∞ (inner R) :=
  fixed_smooth.comp (contDiff_id.const_smul R⁻¹)

theorem smooth_rare (R : ℝ) : ContDiff ℝ ∞ (rare R) :=
  fixed_smooth.comp (contDiff_id.const_smul R⁻¹)

theorem even (R : ℝ) (v : Fin 3 → ℝ) :
    inner R (-v) = inner R v ∧ rare R (-v) = rare R v := by
  simp only [inner,rare,smul_neg,fixed,Guarded.radial_even,and_self]

variable (hR : 0 < R)

include hR in
theorem inner_one (h : square v ≤ (4*R)^2) : inner R v = 1 := by
  have e : square (R⁻¹ • v) ≤ 4^2 := by
    rw [square_scale,inv_pow,inv_mul_le_iff₀ (pow_pos hR 2),mul_comm]
    simpa only [mul_pow] using h
  exact Guarded.radial_one _ _ _ (by norm_num : (4:ℝ)^2 < 16^2) e

include hR in
theorem inner_zero (h : (16*R)^2 ≤ square v) : inner R v = 0 := by
  have e : (16:ℝ)^2 ≤ square (R⁻¹ • v) := by
    rw [square_scale,inv_pow,le_inv_mul_iff₀ (pow_pos hR 2),mul_comm]
    simpa only [mul_pow] using h
  exact Guarded.radial_zero _ _ _ (by norm_num : (4:ℝ)^2 < 16^2) e

include hR in
theorem rare_one (h : square v ≤ R^2) : rare R v = 1 := by
  have e : square (R⁻¹ • v) ≤ 1^2 := by
    rw [square_scale,inv_pow,inv_mul_le_iff₀ (pow_pos hR 2),one_pow,mul_one]
    exact h
  exact Guarded.radial_one _ _ _ (by norm_num : (1:ℝ)^2 < 2^2) e

include hR in
theorem rare_zero (h : (2*R)^2 ≤ square v) : rare R v = 0 := by
  have e : (2:ℝ)^2 ≤ square (R⁻¹ • v) := by
    rw [square_scale,inv_pow,le_inv_mul_iff₀ (pow_pos hR 2),mul_comm]
    simpa only [mul_pow] using h
  exact Guarded.radial_zero _ _ _ (by norm_num : (1:ℝ)^2 < 2^2) e

include hR in
theorem reserve (hv : v ∈ tsupport (rare R)) :
    ∀ᶠ z in 𝓝 v, inner R z = 1 := by
  have sub : tsupport (rare R) ⊆ {z | square z ≤ (2*R)^2} :=
    closure_minimal (fun _ h => le_of_not_ge fun e => h (rare_zero hR e))
      (isClosed_le FrozenLog.smooth_square.continuous continuous_const)
  have e : square v < (4*R)^2 := (sub hv).trans_lt (by nlinarith [sq_pos_of_pos hR])
  filter_upwards [FrozenLog.smooth_square.continuous.continuousAt.eventually_lt
    continuousAt_const e] with z hz
  exact inner_one hR hz.le

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.inner
#print axioms XuGap.RareIntegral.rare
#print axioms XuGap.RareIntegral.inner_range
#print axioms XuGap.RareIntegral.rare_range
#print axioms XuGap.RareIntegral.smooth_inner
#print axioms XuGap.RareIntegral.smooth_rare
#print axioms XuGap.RareIntegral.even
#print axioms XuGap.RareIntegral.inner_one
#print axioms XuGap.RareIntegral.inner_zero
#print axioms XuGap.RareIntegral.rare_one
#print axioms XuGap.RareIntegral.rare_zero
#print axioms XuGap.RareIntegral.reserve
