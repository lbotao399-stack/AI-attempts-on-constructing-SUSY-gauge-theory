import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! Algebra of an already normalized signed window and its resolvent price.
The estimates retain the vacuum error from discarding a signed bad set. -/

namespace D10.ReferenceWindow
open scoped BigOperators Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive good part charges its full mass times the pointwise error.
The bad set does not occur in this lemma. -/
theorem good_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → E)
    (b : E) (e : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (he : ∀ i ∈ s, ‖f i - b‖ ≤ e) :
    ‖(∑ i ∈ s, w i • f i) - (∑ i ∈ s, w i) • b‖ ≤ e * ∑ i ∈ s, w i := by
  rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ‖w i • f i - w i • b‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, w i * e := Finset.sum_le_sum fun i hi => by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (he i hi) (hw i hi)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- Good and bad vacuum masses add to one for the normalized original law.
The bad vacuum mass is signed and the bad observable numerator is vector valued. -/
theorem normalized_split (good bad b : E) (g v e errN errVac : ℝ)
    (unity : g+v=1) (he : 0 ≤ e) (hg : ‖good-g • b‖ ≤ e*g)
    (hn : ‖bad‖ ≤ errN) (hv : |v| ≤ errVac) :
    ‖good+bad-b‖ ≤ e + errN + ‖b‖*errVac + e*errVac := by
  have hw : good+bad-b = (good-g • b)+bad - v • b := by
    calc
      good+bad-b = good+bad - (g+v) • b := by rw [unity, one_smul]
      _ = _ := by rw [add_smul]; abel
  have hmass : g ≤ 1+errVac := by linarith [neg_le_abs v]
  have hscale : ‖v • b‖ ≤ errVac * ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  calc
    _ = ‖(good-g • b)+bad - v • b‖ := congrArg norm hw
    _ ≤ (‖good-g • b‖+‖bad‖)+‖v • b‖ :=
      le_trans (norm_sub_le _ _) (add_le_add_left (norm_add_le _ _) _)
    _ ≤ e*(1+errVac) + errN + errVac*‖b‖ :=
      add_le_add (add_le_add (hg.trans (mul_le_mul_of_nonneg_left hmass he)) hn) hscale
    _ = _ := by ring

omit [NormedSpace ℝ E] in
/-- Readings with a common reference can be compared with their two local errors. -/
theorem common_reference (x y b : E) (ex ey : ℝ)
    (hx : ‖x-b‖ ≤ ex) (hy : ‖y-b‖ ≤ ey) : ‖x-y‖ ≤ ex+ey := by
  calc
    _ ≤ ‖x-b‖ + ‖b-y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by simpa [norm_sub_rev b y] using add_le_add hx hy

/-- Resolvent difference with the indicated inverse sides; multiplication
order is essential for noncommuting Wilson operators. -/
theorem resolvent_difference {A : Type*} [Ring A] (D F X Y : A)
    (leftInv : X*D=1) (rightInv : F*Y=1) : X - Y = X*(F-D)*Y := by
  calc
    _ = X*(F*Y) - (X*D)*Y := by rw [leftInv, rightInv, mul_one, one_mul]
    _ = _ := by noncomm_ring

/-- A mass floor on both inverse norms gives the inverse-square Lipschitz price. -/
theorem resolvent_bound {A : Type*} [NormedRing A] (D F X Y : A) (m : ℝ)
    (hm : 0 < m) (leftInv : X*D=1) (rightInv : F*Y=1)
    (hX : ‖X‖ ≤ 1/m) (hY : ‖Y‖ ≤ 1/m) : ‖X-Y‖ ≤ ‖F-D‖/m^2 := by
  rw [resolvent_difference D F X Y leftInv rightInv]
  calc
    _ ≤ ((1/m)*‖F-D‖)*(1/m) := norm_mul_le_of_le (norm_mul_le_of_le hX le_rfl) hY
    _ = _ := by field_simp

/-- For fixed period bound L and physical mass floor M, each price obeys
N a⁸/m² ≤ (L/M²)a⁵ for either sign of the bare mass m. -/
theorem cutoff_power (N a m L M : ℝ) (hN : 0 ≤ N) (ha : 0 < a) (hM : 0 < M)
    (period : N*a ≤ L) (mass : M*a ≤ |m|) : N*a^8/m^2 ≤ (L/M^2)*a^5 := by
  have hma : 0 < M*a := mul_pos hM ha
  have hsq : (M*a)^2 ≤ m^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hma.le mass 2
  calc
    _ ≤ N*a^8/(M*a)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = (N*a)*((1/M^2)*a^5) := by field_simp
    _ ≤ L*((1/M^2)*a^5) := mul_le_mul_of_nonneg_right period (by positivity)
    _ = _ := by ring

/-- Filter version of the physical cutoff power at fixed L,M. The assumptions
are required only eventually along the nominated cutoff trajectory. -/
theorem cutoff_bigO {ι : Type*} (l : Filter ι) (N a m : ι → ℝ) (L M : ℝ)
    (hM : 0 < M) (eventual : ∀ᶠ i in l,
      0 ≤ N i ∧ 0 < a i ∧ N i*a i ≤ L ∧ M*a i ≤ |m i|) :
    (fun i => N i * (a i)^8 / (m i)^2) =O[l] (fun i => (a i)^5) := by
  apply Asymptotics.IsBigO.of_bound (L/M^2)
  filter_upwards [eventual] with i hi
  obtain ⟨hN, ha, hL, hm⟩ := hi
  simpa [Real.norm_eq_abs, abs_of_nonneg hN, abs_of_nonneg ha.le]
    using cutoff_power (N i) (a i) (m i) L M hN ha hM hL hm

#print axioms good_sum
#print axioms normalized_split
#print axioms common_reference
#print axioms resolvent_difference
#print axioms resolvent_bound
#print axioms cutoff_power
#print axioms cutoff_bigO
end D10.ReferenceWindow
