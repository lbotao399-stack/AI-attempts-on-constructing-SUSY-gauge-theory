import SignComparison

/-! # A finite real-mass and single-site test for the original reflection form

The exponent for the inverse comparison mass can depend on N. The finite
bound checks the logarithmic threshold at the actual lattice size.
-/
namespace Paper.Reflection
open Occupied MeasureTheory Filter
open scoped ComplexOrder Topology
noncomputable section
variable {N : ℕ+}

theorem sign_heat_error (p : ℕ) {A : ℝ} (ha : 0 ≤ A) (hn : 393372 ≤ N.val) :
    2 * (A * (N.val:ℝ)^p) * heatError N p ≤ 786744 * A / (N.val:ℝ) := by
  have hx : (1:ℝ) ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have hp := zero_lt_one.trans_le hx
  have hpow : (393372:ℝ) ≤ (N.val:ℝ)^(p+1) := by
    rw [pow_succ]
    exact le_trans (by exact_mod_cast hn : (393372:ℝ) ≤ (N.val:ℝ))
      (le_mul_of_one_le_left hp.le (one_le_pow₀ hx))
  let t := 196686 / (N.val:ℝ)^(p+1)
  have ht : 0 ≤ t := by unfold t; positivity
  have hh : t ≤ 1/2 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith only [hpow]
  have he := Real.add_one_le_exp (-t)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos t)] at he
  have hm : Real.exp t ≤ 2 := by
    linarith only [he,mul_le_mul_of_nonneg_right hh (Real.exp_pos t).le]
  have hb : heatError N p ≤ 2*t := by
    change Real.exp t - 1 ≤ 2*t
    linarith only [he,mul_le_mul_of_nonneg_right hm ht]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(A*(N.val:ℝ)^p))).trans_eq ?_
  unfold t
  rw [pow_succ]
  field_simp
  ring

variable (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (O : GaugeField (N*2) → Grassmann N) (ht : Tame O)
    {m A : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (ha : 0 ≤ A)
    {p d : ℕ} (hd : m⁻¹ ≤ (N.val:ℝ)^d)
    (hp : ((p+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
    (hO : ∀ U : GaugeField (N*2), ∀ f : Grassmann N →ₗ[ℂ] ℂ, ∀ M : ℝ, 0 ≤ M →
      (∀ w : List (Component N), ‖f (word w)‖ ≤ (Real.sqrt m)⁻¹ ^ w.length * M) →
        ‖f (O U)‖ ≤ (A * (N.val:ℝ)^p) * M)

include ht hm hm1 ha hd hp hO in
theorem sign_centered (hn : 393372 ≤ N.val) :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) 1
    let Z := massPartition (opposite N) μ
    0 ≤ heatMoment (opposite N) μ O / heatMoment (opposite N) μ (fun _ => 1) →
    2*m*_root_.deriv Z m ≤ Z m →
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - (expectation β w O + stripCorrection β hw O)‖ ≤
      786744 * A / (N.val:ℝ) := by
  intro μ Z hz hs
  have hr := (stripPath_ae _ 1 _).mpr (weightLaw_regular (wilsonFamily N β hw))
  have hv := stripPath_positive _ (weightLaw_regular (wilsonFamily N β hw))
    (weightLaw_vacuum _ (opposite N)) 1
  obtain ⟨z,hz',he⟩ := sign_comparison (opposite N) hr hv O ht hm hm1
    (show 0 ≤ A * (N.val:ℝ)^p by positivity) hO p d hd hp hz hs
  refine ⟨z,hz',?_⟩
  rw [stripCorrection_eq β hw O ht,add_sub_cancel,← stripPath_one]
  exact he.trans (sign_heat_error p ha hn)

include ht hm hm1 ha hd hp hO in
theorem sign_criterion (hn : 393372 ≤ N.val) (q : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites N, ‖stripResponse β hw O x t‖ ≤
      C * Real.log (N.val:ℝ)^q / (N.val:ℝ)^4) :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) 1
    let Z := massPartition (opposite N) μ
    0 ≤ heatMoment (opposite N) μ O / heatMoment (opposite N) μ (fun _ => 1) →
    2*m*_root_.deriv Z m ≤ Z m →
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w O‖ ≤
      786744 * A / (N.val:ℝ) +
        ((16*C) * (Real.log (N.val:ℝ)^q / (N.val:ℝ)) +
         (24576*C) * (Real.log (N.val:ℝ)^(2+q) / (N.val:ℝ))) := by
  intro μ Z hz hs
  obtain ⟨z,hz',he⟩ := sign_centered β hw O ht hm hm1 ha hd hp hO hn hz hs
  refine ⟨z,hz',?_⟩
  rw [show z - expectation β w O =
    z - (expectation β w O + stripCorrection β hw O) + stripCorrection β hw O by abel]
  exact (norm_add_le _ _).trans (add_le_add he (stripResponse_power β hw O ht q hc hb))

end
end Paper.Reflection
