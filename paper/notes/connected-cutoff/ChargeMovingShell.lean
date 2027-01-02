import ChargeTruncation

/-! # A growing spacelike shell for the full sequence of Schwartz truncations -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paper
open Filter
open scoped Topology SchwartzMap
noncomputable section
variable {T : QuantumTheory}
local notation "Test" => 𝓢(Space,ℂ)
local notation "Word" => List (Field × Test)

private theorem charge_radius_large {δ : ℝ} (hδ : 0 < δ) (A : ℝ) :
    ∀ᶠ R : ℕ in atTop, A+4*(chargeScale R:ℝ)+1 ≤ δ * ((R:ℝ)+1) := by
  filter_upwards [chargeScale_tendsto.eventually (eventually_ge_atTop A),
    chargeScale_tendsto.eventually (eventually_ge_atTop (6/δ))] with R hA hR
  have h := (chargeScale_spec R).1
  have hn := (div_le_iff₀ hδ).mp hR
  calc
    _ ≤ 6*(chargeScale R:ℝ) := by linarith
    _ ≤ ((chargeScale R:ℝ)*δ)*(chargeScale R:ℝ) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = δ * (chargeScale R:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ h (by decide : 2 ≤ 20)).trans (chargeScale_spec R).2.1) hδ.le

private theorem charge_moving_spacelike (x y : Space) {A C : ℝ} (ht : |x 3| ≤ A)
    (hy : ‖y‖ ≤ C) (i : Fin 3) (hi : A+2*C+1 ≤ |x i.castSucc|) :
    lorentzForm (x-y) (x-y) < 0 := by
  have hcy (j : Fin 4) : |y j| ≤ C := (PiLp.norm_apply_le y j).trans hy
  have h1 : |x 3 - y 3| ≤ A+C := (abs_sub _ _).trans (add_le_add ht (hcy 3))
  have h2 : |x 3-y 3| < |x i.castSucc - y i.castSucc| := by
    have h := abs_add_le (x i.castSucc - y i.castSucc) (y i.castSucc)
    rw [sub_add_cancel] at h
    linarith [hcy i.castSucc]
  have h3 := sq_lt_sq.mpr h2
  change lorentzForm (fun j => x j-y j) (fun j => x j-y j) < 0
  simp [lorentzForm,Fin.sum_univ_four,metric]
  have h4 : (x 3-y 3)^2 < (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 := by
    fin_cases i
    · change (x 3-y 3)^2 < (x 0-y 0)^2 at h3
      linarith [sq_nonneg (x 1-y 1),sq_nonneg (x 2-y 2)]
    · change (x 3-y 3)^2 < (x 1-y 1)^2 at h3
      linarith [sq_nonneg (x 0-y 0),sq_nonneg (x 2-y 2)]
    · change (x 3-y 3)^2 < (x 2-y 2)^2 at h3
      linarith [sq_nonneg (x 0-y 0),sq_nonneg (x 1-y 1)]
  linarith only [h4]

namespace IsChargeSequence

theorem moving_spacelike {h : ℕ → Test} (hh : IsChargeSequence h) :
    ∀ᶠ R in atTop, ∀ S ≥ R, ∀ x ∈ tsupport (h S - h R : Test),
      ∀ y : Space, ‖y‖ ≤ 2*(chargeScale R:ℝ) → lorentzForm (x-y) (x-y) < 0 := by
  obtain ⟨A,_,hA⟩ := hh.support
  obtain ⟨b,_,_,hb,_,he⟩ := hh.profiles
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hb
  filter_upwards [charge_radius_large hδ A] with R hR
  let M := A+4*(chargeScale R:ℝ)+1
  have hp (S : ℕ) (hS : R ≤ S) (z : Space) (hz : ∀ i : Fin 3, |z i.castSucc| < M) :
      h S z = (chargeTimeTest h (z 3) : ℂ) := by
    have hM : M ≤ δ*((S:ℝ)+1) := hR.trans (by gcongr)
    have hs : (fun i : Fin 3 => z i.castSucc / ((S:ℝ)+1)) ∈
        Metric.ball (0:Fin 3 → ℝ) δ := by
      rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hδ]
      intro i
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < (S:ℝ)+1),
        div_lt_iff₀ (by positivity : 0 < (S:ℝ)+1)]
      exact (hz i).trans_le hM
    have h' : b (fun i : Fin 3 => z i.castSucc / ((S:ℝ)+1)) = 1 := hball hs
    rw [he,chargeProfile,h',Complex.ofReal_one,mul_one]
  intro S hS x hx y hy
  have hx3 : |x 3| ≤ A := by
    rcases tsupport_sub (h S) (h R) hx with h|h
    · exact (hA S x h).1
    · exact (hA R x h).1
  have hs : tsupport (h S - h R : Test) ⊆ {z : Space | ∃ i : Fin 3, M ≤ |z i.castSucc|} := by
    refine closure_minimal (fun z hz => ?_) ?_
    · change ∃ i : Fin 3, M ≤ |z i.castSucc|
      by_contra! hlt
      change h S z - h R z ≠ 0 at hz
      exact hz (by rw [hp S hS z hlt,hp R le_rfl z hlt,sub_self])
    · rw [Set.setOf_exists]
      exact isClosed_iUnion_of_finite fun i =>
        isClosed_le continuous_const
          (EuclideanSpace.proj i.castSucc : Space →L[ℝ] ℝ).continuous.abs
  obtain ⟨i,hi⟩ := hs hx
  apply charge_moving_spacelike x y hx3 hy i
  unfold M at hi
  linarith

end IsChargeSequence
end
end Paper
