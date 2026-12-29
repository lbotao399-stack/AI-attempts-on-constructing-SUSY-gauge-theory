import XuGap.Sprint02Readback
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Pick a cut by the actual prefactor, with no bound on the number of possible
births. This form allows strict inequalities in the admitted window length
and makes explicit why a coupling power suffices.
-/

noncomputable section
namespace XuGap.Sprint02
open Filter Topology

theorem growth_power {D r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    ∃ m : ℕ, D * r^m ≤ 1 := by
  have h : Tendsto (fun m : ℕ => D * r^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr h1).const_mul D
  exact (h.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by linarith))).exists

theorem moving_cut {D p ε r δ : ℝ} {H m : ℕ} (hD : 1 ≤ D) (hp : 1 ≤ p)
    (he : 0 ≤ ε) (hr : 0 ≤ r) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hm : D * r^m ≤ 1) (hH : p * r^H ≤ δ)
    (hsmall : D * (ε * p^(m+1)) ≤ δ^(m+1)) :
    ∃ j ≤ H, p * ε * D^j ≤ δ ∧ p * r^j ≤ δ := by
  classical
  have hD0 : 0 ≤ D := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hex : ∃ j : ℕ, p * r^j ≤ δ := ⟨H, hH⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hH, ?_, Nat.find_spec hex⟩
  have hpos : 0 < Nat.find hex := by
    by_contra! hh
    have hz := Nat.find_spec hex
    rw [Nat.eq_zero_of_le_zero hh, pow_zero, mul_one] at hz
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hprev := Nat.find_min hex (show k < Nat.find hex by rw [hk]; exact Nat.lt_succ_self _)
  have hprev' : δ ≤ p * r^k := le_of_not_ge hprev
  have hpow : (D * r^m)^k ≤ 1 := by
    simpa using pow_le_pow_left₀ (by positivity) hm k
  rw [hk]
  apply (mul_le_mul_right (pow_pos hδ m)).mp
  calc
    _ ≤ p * ε * D^(k+1) * (p*r^k)^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hprev' m) (by positivity)
    _ = D * (ε * p^(m+1)) * (D*r^m)^k := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k m]
      ring
    _ ≤ D * (ε * p^(m+1)) := mul_le_of_le_one_right (by positivity) hpow
    _ ≤ δ^(m+1) := hsmall
    _ = δ * δ^m := by ring

/-- A limit criterion for the bare norm or any nonnegative upper bound.
Only one fixed power m+1 is needed once D and r have been fixed. -/
theorem moving_limit {ι : Type} {l : Filter ι} {D r U V : ℝ} {m : ℕ}
    (p ε w : ι → ℝ) (H : ι → ℕ)
    (hD : 1 ≤ D) (hr : 0 ≤ r) (hm : D * r^m ≤ 1) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsmall : Tendsto (fun i => ε i * p i^(m+1)) l (𝓝 0))
    (hlate : Tendsto (fun i => p i * r^(H i)) l (𝓝 0))
    (hbound : ∀ᶠ i in l, 1 ≤ p i ∧ 0 ≤ ε i ∧ 0 ≤ w i ∧
      ∀ j ≤ H i, w i ≤ U * (p i * ε i * D^j) + V * (p i * r^j)) :
    Tendsto w l (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hbound] with i hi
    exact ha.trans_le hi.2.2.1
  · intro a ha
    let δ := min (1/2 : ℝ) (a / (U+V+1))
    have hsum : 0 < U+V+1 := by linarith
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos ha hsum)
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hδa : δ * (U+V+1) ≤ a := (le_div_iff₀ hsum).mp (min_le_right _ _)
    have hds : Tendsto (fun i => D * (ε i * p i^(m+1))) l (𝓝 0) := by
      simpa using hsmall.const_mul D
    filter_upwards [hbound, hlate.eventually (ge_mem_nhds hδ),
      hds.eventually (ge_mem_nhds (pow_pos hδ (m+1)))] with i hi hH hs
    obtain ⟨j,hj,hx,hy⟩ := moving_cut hD hi.1 hi.2.1 hr hδ hδ1 hm hH hs
    linarith only [hi.2.2.2 j hj, mul_le_mul_of_nonneg_left hx hU,
      mul_le_mul_of_nonneg_left hy hV, hδa, hδ]

end XuGap.Sprint02

#print axioms XuGap.Sprint02.growth_power
#print axioms XuGap.Sprint02.moving_cut
#print axioms XuGap.Sprint02.moving_limit
