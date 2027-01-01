import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Filter Topology Set
namespace ActualBoundedDeficitCalibration432

theorem bad_energy_bounds {a m e c M ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε)
    (ha : c ≤ a) (hm : |m| ≤ M)
    (he : e = -m/a) (hbad : e < -ε) :
    c ≤ a ∧ a ≤ M/ε ∧ ε*c ≤ m ∧ m ≤ M := by
  have hap : 0 < a := hc.trans_le ha
  have hb0 : -m/a < -ε := by simpa only [he] using hbad
  have hb : -m < -ε*a := (div_lt_iff₀ hap).mp hb0
  have hmup := (le_abs_self m).trans hm
  have hl : ε*a < m := by linarith
  have hu : a ≤ M/ε := (le_div_iff₀ hε).mpr (by
    rw [mul_comm]; exact hl.le.trans hmup)
  exact ⟨ha,hu,(mul_le_mul_of_nonneg_left ha hε.le).trans hl.le,hmup⟩

theorem positive_mass_limit {a m e : ℕ→ℝ} {c M ε m0 : ℝ}
    (hc : 0 < c) (hε : 0 < ε)
    (ha : ∀ j, c ≤ a j) (hm : ∀ j, |m j| ≤ M)
    (he : ∀ j, e j = -m j/a j) (hbad : ∀ j, e j < -ε)
    {u : ℕ→ℕ}
    (hlim : Tendsto (m ∘ u) atTop (𝓝 m0)) : 0 < m0 := by
  have h : ε*c ≤ m0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun j =>
    (bad_energy_bounds hc hε (ha (u j)) (hm (u j)) (he (u j)) (hbad (u j))).2.2.1)
  exact (mul_pos hε hc).trans_le h

theorem bad_sequence_impossible {a m e : ℕ→ℝ} {c M ε m0 : ℝ}
    (hc : 0 < c) (hε : 0 < ε)
    (ha : ∀ j, c ≤ a j) (hm : ∀ j, |m j| ≤ M)
    (he : ∀ j, e j = -m j/a j) (hbad : ∀ j, e j < -ε)
    {u : ℕ→ℕ} (hlim : Tendsto (m ∘ u) atTop (𝓝 m0)) (hsign : m0 ≤ 0) : False :=
  (not_lt_of_ge hsign) (positive_mass_limit hc hε ha hm he hbad hlim)

theorem fixed_prefix_size_bound (s : ℕ→ℝ) (q : ℕ) (D c : ℝ)
    (hD : 1≤D) (hc : c≤s 0)
    (step : ∀ i<q,s i≤D*s (i+1)) : c≤D^q*s q := by
  have hi : ∀ k : ℕ,k≤q → c≤D^k*s k := by
    intro k
    induction k with
    | zero => intro; simpa using hc
    | succ k ih =>
      intro hk
      have hk' : k<q := by omega
      calc
        c ≤ D^k*s k := ih hk'.le
        _ ≤ D^k*(D*s (k+1)) := mul_le_mul_of_nonneg_left (step k hk') (by positivity)
        _ = D^(k+1)*s (k+1) := by rw [pow_succ]; ring
  exact hi q le_rfl

end ActualBoundedDeficitCalibration432
#print axioms ActualBoundedDeficitCalibration432.bad_energy_bounds
#print axioms ActualBoundedDeficitCalibration432.positive_mass_limit
#print axioms ActualBoundedDeficitCalibration432.bad_sequence_impossible
#print axioms ActualBoundedDeficitCalibration432.fixed_prefix_size_bound
