import StressNoise.Alternate

/-! Sparse errors can invalidate all three signed means even for nonnegative reported readings. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration

def squares : Set ℕ := {n | n.sqrt * n.sqrt = n}

theorem squares_count (n : ℕ) :
    ((Finset.range n).filter (· ∈ squares)).card ≤ n.sqrt+1 := by
  rw [← Finset.card_range (n.sqrt+1)]
  apply Finset.card_le_card_of_injOn Nat.sqrt
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.sqrt_le_sqrt (Finset.mem_range.mp (Finset.mem_filter.mp hk).1).le))
  · intro i hi j hj he
    have h1 : i.sqrt * i.sqrt = i := (Finset.mem_filter.mp hi).2
    have h2 : j.sqrt * j.sqrt = j := (Finset.mem_filter.mp hj).2
    exact h1.symm.trans ((congrArg (fun x : ℕ => x*x) he).trans h2)

theorem squares_sparse : sparse squares := by
  intro ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (2/ε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
  filter_upwards [eventually_ge_atTop (m*m)] with n hn
  have hs : (m:ℝ) ≤ (n.sqrt:ℝ) := by exact_mod_cast Nat.le_sqrt.mpr hn
  have h₃ : (n.sqrt:ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  have h₄ := (div_lt_iff₀ he).mp (h₂.trans_le hs)
  calc
    _ ≤ ((n.sqrt + 1 : ℕ) : ℝ) := by exact_mod_cast squares_count n
    _ ≤ (n.sqrt:ℝ) * n.sqrt * ε := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n.sqrt) (sub_nonneg.mpr h₄.le)]
    _ ≤ _ := mul_le_mul_of_nonneg_right h₃ he.le

def spike (n : ℕ) : ℝ := if n ∈ squares then (n:ℝ) else 0

def spikes (n : ℕ) := repeatValue (1+spike n)

theorem spikes_reliable : reliable spikes (fun _ => flat) := by
  intro δ hδ
  refine sparse_down squares_sparse ?_
  intro n hn
  by_contra he
  apply hn
  simp [accurate,spikes,repeatValue,spike,he,flat,quad,hδ.le]

theorem spikes_unsigned : ¬ signed spikes (fun _ => flat) := by
  intro h
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h.1 (1/2) (by norm_num))
  let m := (M+2)*(M+2)
  have hm : M+2 ≤ m := Nat.le_mul_self _
  have hs : m ∈ squares := by simp [squares,m,Nat.sqrt_eq]
  have hl : spike m ≤ ∑ i ∈ Finset.range (m+1), spike i :=
    Finset.single_le_sum (f:=spike) (fun i _ => by unfold spike; split <;> positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
  rw [spike,if_pos hs] at hl
  have hu := hM (m+1) (by omega)
  simp only [spikes,repeatValue,flat,quad,zero_mul,mul_zero,zero_add,Finset.sum_add_distrib,
    add_sub_cancel_left] at hu
  have hp : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  push_cast at hu
  linarith [(le_abs_self (∑ i ∈ Finset.range (m+1), spike i))]

#print axioms XuGap.StressNoise.squares
#print axioms XuGap.StressNoise.squares_count
#print axioms XuGap.StressNoise.squares_sparse
#print axioms XuGap.StressNoise.spike
#print axioms XuGap.StressNoise.spikes
#print axioms XuGap.StressNoise.spikes_reliable
#print axioms XuGap.StressNoise.spikes_unsigned

end XuGap.StressNoise
