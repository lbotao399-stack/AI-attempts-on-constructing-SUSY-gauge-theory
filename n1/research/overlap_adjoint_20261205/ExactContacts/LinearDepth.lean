import ExactContacts.UniformNear

/-!
# A universal linear binomial depth for every geometry and precision
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Volume

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open SeaDisk BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeDag.BoundsSplit LatticeDag.Ordered LinkVolume
variable {tr : Trajectory} {i N j k m b : ℕ}
open XuGap.OriginalMeasure LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {g : Geometry} {β C r t : ℝ}
variable {v l d : ℕ}

theorem depth_price (p : 1 ≤ C) :
    ∃ k : ℕ, 0 < k ∧ ∀ v l d : ℕ, 0 < v → k*(v+l) ≤ d →
      C^v*(256*(1023/1024:ℝ)^d) ≤ (1/2:ℝ)^(v+l) := by
  have h := zero_lt_one.trans_le p
  obtain ⟨j,a⟩ := exists_pow_lt_of_lt_one (show 0 < 1/2/(C*256) by positivity)
    (by norm_num : (1023/1024:ℝ) < 1)
  refine ⟨j+1,by omega,fun v l d w e => ?_⟩
  have u : C*256*(1023/1024:ℝ)^(j+1) ≤ 1/2 :=
    (le_div_iff₀' (by positivity)).mp
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)).trans a.le)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) u (v+l))
  rw [←mul_assoc,mul_pow,mul_pow,←pow_mul]
  exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ p (by omega))
    (le_self_pow₀ (by norm_num) (by omega)) (by norm_num) (by positivity))
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) e) (by positivity) (by positivity)

theorem word_budget (p : 1 ≤ C) {x : ℝ} (a : 0 ≤ r)
    (u : (C*Real.exp 6)^v * r ≤ x) :
    C^v*r ≤ x := by
  apply le_trans _ u
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans p)
    (le_mul_of_one_le_right (zero_le_one.trans p) (Real.one_le_exp (by norm_num))) _) a

theorem moment_budget {x : ℝ} (j : ℕ)
    (u : (C*Real.exp 6)^v * r ≤ x) :
    C^v*r*(Real.exp 6^v*(j.factorial:ℝ)) ≤ x*(j.factorial:ℝ) := by
  rw [mul_pow] at u
  apply le_trans _ (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

end ExactContacts.Volume
