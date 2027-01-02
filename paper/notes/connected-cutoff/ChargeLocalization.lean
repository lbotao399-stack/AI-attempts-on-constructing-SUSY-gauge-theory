import ChargeSequence

/-! # Localization for every charge sequence in Paper.Target -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paper
open Filter MeasureTheory Set
open scoped Topology ContDiff SchwartzMap
noncomputable section
variable {h h' : ℕ → 𝓢(Space,ℂ)}

/-- The time profile can always be recovered on the spatial axis. -/
def chargeTimeTest (h : ℕ → 𝓢(Space,ℂ)) (τ : ℝ) : ℝ :=
  (h 0 (EuclideanSpace.single 3 τ)).re

namespace IsChargeSequence

theorem profiles (hh : IsChargeSequence h) :
    ∃ b : (Fin 3 → ℝ) → ℝ, HasCompactSupport (chargeTimeTest h) ∧
      (∫ τ, chargeTimeTest h τ) = 1 ∧ (∀ᶠ y in 𝓝 0, b y = 1) ∧ HasCompactSupport b ∧
      ∀ R, ⇑(h R) = chargeProfile (chargeTimeTest h) b R := by
  obtain ⟨t,b,ht,hi,hb,hc,he⟩ := hh
  have hz : b 0 = 1 := hb.self_of_nhds
  have heq : chargeTimeTest h = t := by
    funext τ
    have h0 (i : Fin 3) : i.castSucc ≠ (3:Fin 4) := by fin_cases i <;> decide
    unfold chargeTimeTest
    rw [he]
    simp [h0,show (fun _ : Fin 3 => (0:ℝ)) = 0 from rfl,hz]
  rw [heq]
  exact ⟨b,ht,hi,hb,hc,fun R => funext (he R)⟩

end IsChargeSequence

namespace IsChargeSequence

theorem time_integral (hh : IsChargeSequence h) :
    (∫ τ, chargeTimeTest h τ) = 1 := by
  obtain ⟨_,_,hi,_⟩ := hh.profiles
  exact hi

end IsChargeSequence

namespace IsChargeSequence

theorem support (hh : IsChargeSequence h) :
    ∃ A B : ℝ, ∀ R : ℕ, ∀ x ∈ tsupport (h R),
      |x 3| ≤ A ∧ ∀ i : Fin 3, |x i.castSucc| ≤ B * ((R:ℝ)+1) := by
  obtain ⟨b,ht,_,_,hb,he⟩ := hh.profiles
  obtain ⟨A,hA⟩ := ht.exists_bound_of_continuousOn (f:=id) continuousOn_id
  obtain ⟨B,hB⟩ := hb.exists_bound_of_continuousOn (f:=id) continuousOn_id
  refine ⟨A,B,fun R x hx => ?_⟩
  rw [he] at hx
  exact chargeProfile_support (t:=chargeTimeTest h) (b:=b) hA hB R hx

end IsChargeSequence

namespace IsChargeSequence

theorem eventually_plateau (hh : IsChargeSequence h) (M : ℝ) :
    ∀ᶠ R in atTop, ∀ x : Space, (∀ i : Fin 3, |x i.castSucc| ≤ M) →
      h R x = (chargeTimeTest h (x 3) : ℂ) := by
  obtain ⟨b,_,_,hb,_,he⟩ := hh.profiles
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hb
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (M/δ))]
    with R hR
  intro x hx
  have hp : 0 < (R:ℝ)+1 := by positivity
  have hs : (fun i : Fin 3 => x i.castSucc / ((R:ℝ)+1)) ∈ Metric.ball (0 : Fin 3 → ℝ) δ := by
    rw [Metric.mem_ball,dist_zero_right]
    refine lt_of_le_of_lt (b:=M / ((R:ℝ)+1)) ?_ ?_
    · have hm := (abs_nonneg _).trans (hx 0)
      rw [pi_norm_le_iff_of_nonneg (div_nonneg hm hp.le)]
      intro i
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]
      exact div_le_div_of_nonneg_right (hx i) hp.le
    · rw [div_lt_iff₀ hp,mul_comm]
      exact (div_lt_iff₀ hδ).mp (lt_trans hR (lt_add_one _))
  have H : b (fun i : Fin 3 => x i.castSucc / ((R:ℝ)+1)) = 1 := hball hs
  rw [he,chargeProfile,H,Complex.ofReal_one,mul_one]

end IsChargeSequence

private theorem charge_spacelike (x y : Space) {A C : ℝ} (ht : |x 3| ≤ A) (hy : ‖y‖ ≤ C)
    (i : Fin 3) (hi : A+2*C+1 ≤ |x i.castSucc|) : lorentzForm (x-y) (x-y) < 0 := by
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

/-- Two spatial truncations with the same time profile differ eventually
only at spacelike separation from any fixed compact probe. -/
theorem spacelike_difference (hh : IsChargeSequence h)
    (hh' : IsChargeSequence h') (ht : chargeTimeTest h = chargeTimeTest h')
    {g : 𝓢(Space,ℂ)} (hg : HasCompactSupport g) :
    ∃ N : ℕ, ∀ R ≥ N, ∀ S ≥ N, ∀ x ∈ tsupport (h R - h' S : 𝓢(Space,ℂ)),
      ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0 := by
  obtain ⟨A,_,hA⟩ := hh.support
  obtain ⟨B,_,hB⟩ := hh'.support
  obtain ⟨C,hC⟩ := hg.exists_bound_of_continuousOn (f:=id) continuousOn_id
  let M := max A B + 2*C + 1
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hh.eventually_plateau M).and (hh'.eventually_plateau M))
  refine ⟨N,fun R hR S hS x hx y hy => ?_⟩
  have hx3 : |x 3| ≤ max A B := by
    rcases tsupport_sub (h R) (h' S) hx with h|h
    · exact (hA R x h).1.trans (le_max_left _ _)
    · exact (hB S x h).1.trans (le_max_right _ _)
  have hs : tsupport (h R - h' S : 𝓢(Space,ℂ)) ⊆
      {z : Space | ∃ i : Fin 3, M ≤ |z i.castSucc|} := by
    refine closure_minimal (fun z hz => ?_) ?_
    · change ∃ i : Fin 3, M ≤ |z i.castSucc|
      by_contra! hlt
      have h'bound (i : Fin 3) := (hlt i).le
      change h R z - h' S z ≠ 0 at hz
      exact hz (by rw [(hN R hR).1 z h'bound,(hN S hS).2 z h'bound,ht,sub_self])
    · rw [Set.setOf_exists]
      exact isClosed_iUnion_of_finite fun i =>
        isClosed_le continuous_const
          (EuclideanSpace.proj i.castSucc : Space →L[ℝ] ℝ).continuous.abs
  obtain ⟨i,hi⟩ := hs hx
  exact charge_spacelike x y hx3 (hC y hy) i hi

end IsChargeSequence

end
end Paper
