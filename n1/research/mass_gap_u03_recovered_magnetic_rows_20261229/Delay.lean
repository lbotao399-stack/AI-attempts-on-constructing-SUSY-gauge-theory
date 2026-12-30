import XuGap.ActualStationaryVariableRecovery948

/-! Recovery using only a finite tower of substeps. The next incoming mass can be arbitrarily large. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryVariableRoster948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryPlateauRecovery948
variable {B R : ℝ} {i d N : ℕ}

def paid (R B : ℝ) (d : ℕ) := (1/4:ℝ)^d * R ≤ 2*B/3

open Filter Topology in
theorem paid_exists (R : ℝ) (hB : 0 < B) : ∃ d, paid R B d := by
  have t : Tendsto (fun d : ℕ => (1/4:ℝ)^d * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ))
      (by norm_num : (1/4:ℝ) < 1)).mul_const R
  obtain ⟨d,a⟩ := (t.eventually (eventually_lt_nhds (show 0 < 2*B/3 by positivity))).exists
  exact ⟨d,a.le⟩

theorem recover_finite (x : ℕ → ℝ) (hb : 0 ≤ B) (a : x i ≤ R) (h : paid R B d)
    (step : ∀ j, i ≤ j → j < N → x (j+1) ≤ B/4+(1/4)*x j)
    (j : ℕ) (lo : i+d ≤ j) (hi : j ≤ N) : x j ≤ B := by
  have e : ∀ k : ℕ, i+k ≤ N → x (i+k) ≤ (1/4:ℝ)^k * R + B/3 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero,pow_zero,one_mul]
      linarith only [a,hb]
    | succ k ih =>
      intro r
      rw [pow_succ,Nat.add_succ]
      linarith only [ih (by omega),step (i+k) (by omega) (by omega)]
  have base : x (i+d) ≤ B := by
    unfold paid at h
    linarith only [h,e d (by omega)]
  induction j, lo using Nat.le_induction with
  | base => exact base
  | succ k hk ih => linarith only [step k (by omega) (by omega),ih (by omega),hb]

#print axioms XuGap.MagneticGrid.Recovered.paid
#print axioms XuGap.MagneticGrid.Recovered.paid_exists
#print axioms XuGap.MagneticGrid.Recovered.recover_finite

end XuGap.MagneticGrid.Recovered
end
