import ShortGrowth
import HeatPair

/-! # From scaled polynomial bounds to all physical energies K ≥ 1 -/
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

def shortPrice (V : ℝ → ℝ → H →L[ℂ] H) : Prop :=
  ∃ (C N : ℝ) (n : ℕ), 0 ≤ N ∧ heatGrowth V C N n

variable {X Y : ℝ → ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem short_majorize {C N R : ℝ} {n m : ℕ} (h : heatGrowth X C N n)
    (h₁ : N ≤ R) (h₂ : n ≤ m) : heatGrowth X C R m := by
  refine ⟨h.1,?_⟩
  filter_upwards [h.2,eventually_ge_atTop 0] with t ht hp
  intro K hk
  exact (ht K hk).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₁ hp)) h.1)
    (pow_le_pow_right₀ hk h₂) (pow_nonneg (zero_le_one.trans hk) _)
    (mul_nonneg h.1 (Real.exp_pos _).le))

omit [CompleteSpace H] in
theorem short_combine (hx : shortPrice X) (hy : shortPrice Y) (c : ℂ) :
    shortPrice (fun t K => X t K + c • Y t K) := by
  obtain ⟨A,R,n,ha,h⟩ := hx
  obtain ⟨B,S,m,_,k⟩ := hy
  have h₁ := short_majorize h (le_max_left R S) (le_max_left n m)
  have h₂ := short_majorize k (le_max_right R S) (le_max_right n m)
  refine ⟨A+‖c‖*B,_,max n m,ha.trans (le_max_left R S),
    add_nonneg h.1 (mul_nonneg (norm_nonneg _) k.1),?_⟩
  filter_upwards [h₁.2,h₂.2] with t ht hu
  intro K hk
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul c (Y t K)]
  refine (add_le_add (ht K hk) (mul_le_mul_of_nonneg_left (hu K hk) (norm_nonneg _))).trans_eq ?_
  ring

theorem short_unscale (hr : r ∈ Ioc (0:ℝ) 1) {K C : ℝ} (hk : 1 ≤ K) {M n : ℕ} {W : Ops D}
    (h : cutGrowth (sector s hr.1) ((↑(r^M):ℂ) • W) C n) :
    ‖cutAt s K W‖ ≤ C * 2^n / r^M * K^n := by
  have hp := zero_lt_one.trans_le hk
  have h₀ := hr.1
  have e := mul_pos h₀ hp
  have a := h.2 (r*K) e
  rw [cut_units s h₀ e,mul_div_cancel_left₀ _ h₀.ne',map_smul,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ r^M)] at a
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (r^M),mul_assoc C,← mul_pow]
  exact a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by nlinarith [hr.2] : 1+r*K ≤ 2*K) _) h.1)

theorem short_ordered (loc : P.Local g q.positive hookTests) (hw : w 0 = 0)
    (hu : ‖w‖ = 1) (a b : Λ) (h : ∀ t : ℝ, ∀ K : ℝ, 1 ≤ K →
      Tendsto (fun j => cutAt s K (orderedWord g q.positive P a b w (Real.exp (-t)) j))
        atTop (𝓝 (X t K))) : shortPrice X := by
  obtain ⟨n,C,hC,bound⟩ := short_growth (q := q) loc hw hu a b
  let M := (P.point a).order + (P.point b).order
  refine ⟨C*2^n,(M:ℝ),n,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hr : Real.exp (-t) ∈ Ioc (0:ℝ) 1 := ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by linarith)⟩
  intro K hk
  apply le_of_tendsto (h t K hk).norm
  filter_upwards [bound _ hr] with j hj
  refine (short_unscale hr hk hj).trans_eq ?_
  change C * 2^n / Real.exp (-t)^M * K^n = _
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg,div_inv_eq_mul]

#print axioms XuGap.EnergyUnits.short_majorize
#print axioms XuGap.EnergyUnits.short_combine
#print axioms XuGap.EnergyUnits.short_unscale
#print axioms XuGap.EnergyUnits.short_ordered

end EnergyUnits
end XuGap
