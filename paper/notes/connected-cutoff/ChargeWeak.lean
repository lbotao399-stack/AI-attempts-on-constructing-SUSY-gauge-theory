import ChargeAverage

/-! # Weak vacuum limit from two quadratic estimates

The proof only uses spatial translations and the odd-word locality
estimate. The two norm bounds concern the current on the vacuum,
independently of any compact test word against which it is paired.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Paper
open Filter
open scoped InnerProductSpace SchwartzMap Topology
noncomputable section
variable {T : QuantumTheory}
local notation "Word" => List (Field × 𝓢(Space,ℂ))

private theorem charge_balance {x u A B N : ℝ} (hx : 1 ≤ x)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 < N) (hNx : 32*N^5 ≤ x)
    (h : ∀ m : ℕ, 0 < m → u ≤ A*x/(m:ℝ)^3 + B*(m:ℝ)^2/x) :
    u ≤ (32*A+B)/N := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hx (by norm_num : 1 < (32:ℝ))
  let n : ℕ := 2^j
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have hn' : (n:ℝ)^5 = 32^j := by
    unfold n
    push_cast
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  have hl : (n:ℝ)^5 ≤ x := hn'.trans_le hj
  have hu : x < 32 * (n:ℝ)^5 := by rw [hn',mul_comm,← pow_succ]; exact hj'
  have hNn : N ≤ (n:ℝ) := by
    by_contra! h'
    have h1 : 32 * (n:ℝ)^5 ≤ 32*N^5 := by gcongr
    exact (not_lt.mpr (h1.trans hNx)) hu
  have hx' := zero_lt_one.trans_le hx
  refine (h (n^2) (by unfold n; positivity)).trans ?_
  push_cast
  refine le_trans (b:=(32*A+B)/(n:ℝ)) ?_ (div_le_div_of_nonneg_left (by positivity) hN hNn)
  rw [add_div]
  apply add_le_add
  · calc
      _ ≤ A*(32*(n:ℝ)^5)/((n:ℝ)^2)^3 := by gcongr
      _ = _ := by field_simp
  · calc
      _ ≤ B*((n:ℝ)^2)^2/(n:ℝ)^5 := by gcongr
      _ = _ := by field_simp

namespace IsWightman

/-- The spatial Lipschitz control may decay even though the current
norm grows. Both estimates only need to hold eventually. -/
theorem charge_odd_weak (hw : IsWightman T)
    (w : Word) (ho : chargeWordSign w = -1) (hc : ∀ p ∈ w, HasCompactSupport p.2)
    (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum) (q : ℕ → T.H)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hq : ∀ᶠ R in atTop, ‖q R‖^2 ≤ C * ((R:ℝ)+1))
    (hd : ∀ᶠ R in atTop, ∀ a : Space, a 3 = 0 →
      ‖T.poincare a 1 (q R) - q R‖^2 ≤ D/((R:ℝ)+1) * ‖a‖^2) :
    Tendsto (fun R => ⟪(T.word w Ω:T.H),q R⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨L,hL,hb⟩ := compact_word_radius w hc
  let A := 2 * (‖(T.word w Ω:T.H)‖^2 + ‖(T.chargeAdjWord w Ω:T.H)‖^2) * C
  let B := 2 * ‖(T.word w Ω:T.H)‖^2 * D * (3 * (4*L+1)^2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let N := (32*A+B)/ε^2+1
  have hN : 0 < N := by unfold N; positivity
  have hε' : (32*A+B)/N < ε^2 := by
    rw [div_lt_iff₀ hN,mul_comm (ε^2) N]
    exact (div_lt_iff₀ (by positivity : 0 < ε^2)).mp (lt_add_one _)
  filter_upwards [hq,hd,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (32*N^5))] with R hq' hd' hR
  rw [dist_zero_right]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  refine lt_of_le_of_lt (charge_balance (x:=(R:ℝ)+1) (by simp) hA hB hN
    (hR.trans (le_add_of_nonneg_right zero_le_one)) ?_) hε'
  intro m hm
  refine (hw.charge_average_bound w ho Ω hΩ hL hb (q R) (by positivity) hd' m hm).trans ?_
  calc
    _ ≤ 2 * ((‖(T.word w Ω:T.H)‖^2 + ‖(T.chargeAdjWord w Ω:T.H)‖^2) *
        (C*((R:ℝ)+1)) / (m:ℝ)^3 +
        ‖(T.word w Ω:T.H)‖^2 * (D/((R:ℝ)+1)*(3*(4*L+1)^2*(m:ℝ)^2))) := by gcongr
    _ = _ := by unfold A B; ring

end IsWightman

namespace IsWightman

/-- Direct physical current specialization, including the even sector
where every matrix element already vanishes before taking the limit. -/
theorem supercurrent_weak_vacuum (hw : IsWightman T)
    (z y : ℂ) (α : Fin 2) (h : ℕ → 𝓢(Space,ℂ))
    (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hq : ∀ᶠ R in atTop,
      ‖(T.supercurrent z y 3 (Fin.castAdd 2 α) (h R) Ω:T.H)‖^2 ≤ C * ((R:ℝ)+1))
    (hd : ∀ᶠ R in atTop, ∀ a : Space, a 3 = 0 →
      ‖T.poincare a 1 (T.supercurrent z y 3 (Fin.castAdd 2 α) (h R) Ω) -
        (T.supercurrent z y 3 (Fin.castAdd 2 α) (h R) Ω:T.H)‖^2 ≤
        D/((R:ℝ)+1) * ‖a‖^2)
    (w : Word) (hc : ∀ p ∈ w, HasCompactSupport p.2) :
    Tendsto (fun R => ⟪(T.word w Ω:T.H),
      (T.supercurrent z y 3 (Fin.castAdd 2 α) (h R) Ω:T.H)⟫_ℂ) atTop (𝓝 0) := by
  rcases chargeSign_cases w with he|ho
  · simp_rw [hw.even_supercurrent_zero w he z y _ _ _ Ω hΩ]
    exact tendsto_const_nhds
  · exact hw.charge_odd_weak w ho hc Ω hΩ
      (fun R => T.supercurrent z y 3 (Fin.castAdd 2 α) (h R) Ω) hC hD hq hd

end IsWightman

end
end Paper
