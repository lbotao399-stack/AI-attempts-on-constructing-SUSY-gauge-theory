import RareIntegral.Profiles

/-! A single one-block profile bound through the chosen order. The moving argument pays its physical velocity divided by R only in positive derivative orders. -/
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {f : E → Fin 3 → ℝ} {F : E → ℂ}

def budget (N : ℕ) :=
  max (ProtectedIntegral.cost N 1)
    (finite_orders (by norm_num : (4:ℝ)^2 < 16^2) (Fin 3) N).choose

theorem rare_budget (N : ℕ) : ProtectedIntegral.Uniform N 1 (budget N) := by
  have q := ProtectedIntegral.cost_spec N (by norm_num : (0:ℝ) < 1)
  exact ⟨q.1.trans (le_max_left _ _),fun i hi v => (q.2 i hi v).trans (le_max_left _ _)⟩

theorem inner_budget (N : ℕ) :
    1 ≤ budget N ∧ ∀ i ≤ N, ∀ v : Fin 3 → ℝ,
      ‖iteratedFDeriv ℝ i (fixed 4 16) v‖ ≤ budget N := by
  have q := (finite_orders (by norm_num : (4:ℝ)^2 < 16^2) (Fin 3) N).choose_spec
  exact ⟨q.1.trans (le_max_right _ _),fun i hi v => (q.2 i hi v).trans (le_max_right _ _)⟩

def scale (R A D : ℝ) := (1+A/R)*D

def rate (N : ℕ) (R A D : ℝ) := charge N (scale R A D) (budget N)

variable (hr : 0 < R) (ha : 0 ≤ A) (hd : 0 ≤ D) (p : HeldChart.speed N u A D f)

include hr ha hd in
theorem scale_nn : 0 ≤ scale R A D := by unfold scale; positivity

include hr ha hd in
theorem rate_nn (N : ℕ) : 0 ≤ rate N R A D :=
  charge_nn _ (scale_nn hr ha hd) (inner_budget N).1

include hr ha hd p in
theorem rescale : HeldChart.speed N u R (scale R A D) f := by
  refine ⟨p.1,fun i hi le => (p.2 i hi le).trans ?_⟩
  have a : 1 ≤ 1+A/R := le_add_of_nonneg_right (div_nonneg ha hr.le)
  rw [scale,mul_pow,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀' hr).mp ?_) (pow_nonneg hd _)
  exact (le_add_of_nonneg_left zero_le_one).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ a hi)

include hr ha hd p in
theorem rare_cost :
    priced N u (rate N R A D) 1 (fun w => (rare R (f w):ℂ)) := by
  simpa only [cutoff,rare,mul_one,rate] using
    ProtectedIntegral.price hr (scale_nn hr ha hd) (rare_budget N) (rescale hr ha hd p)

include hr ha hd p in
theorem inner_cost :
    priced N u (rate N R A D) 1 (fun w => (inner R (f w):ℂ)) := by
  have b := inner_budget N
  have h := scale_nn hr ha hd
  have hb := zero_le_one.trans b.1
  have e := FrozenLog.compose (FrozenLog.unscale hr (rescale hr ha hd p)) le_rfl h
    (fixed_smooth (a:=4) (b:=16)) hb (fun i hi => b.2 i hi _)
  have val : ‖(inner R (f u):ℂ)‖ ≤ 1 := by
    have q := inner_range R (f u)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg q.1]
    exact q.2
  refine (KernelJets.toComplex u e).shrink val h ?_ ?_
  · exact le_mul_of_one_le_right h (le_add_of_nonneg_right (by positivity))
  rw [rate,charge,mul_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) h

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.budget
#print axioms XuGap.RareIntegral.rare_budget
#print axioms XuGap.RareIntegral.inner_budget
#print axioms XuGap.RareIntegral.scale
#print axioms XuGap.RareIntegral.rate
#print axioms XuGap.RareIntegral.scale_nn
#print axioms XuGap.RareIntegral.rate_nn
#print axioms XuGap.RareIntegral.rescale
#print axioms XuGap.RareIntegral.rare_cost
#print axioms XuGap.RareIntegral.inner_cost
