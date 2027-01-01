import LatticeLinks.Induction

/-! Recursive links and a uniform estimate for every intermediate lattice. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
open AffineLinks IndexFour
namespace LatticeLinks

variable {X : Type} (S : Sites X) (U : Links X)

def stream : (m : ℕ) → Links (Level X m)
  | 0 => U
  | m+1 => links (S.level m) (dir m) (stream m)

theorem stream_zero : stream S U 0 = U := by
  rw [stream]

theorem stream_next (m : ℕ) :
    stream S U (m+1) = links (S.level m) (dir m) (stream S U m) := by
  rw [stream]

def amount (j : ℕ) : ℝ := (1/4)^j

theorem amount_bounds (j : ℕ) : amount j ∈ Icc (0:ℝ) 1 :=
  ⟨pow_nonneg (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem amount_next (j : ℕ) : amount (j+1) = amount j/4 := by
  rw [amount,pow_succ,amount]
  ring

theorem schedule (j m : ℕ) (hm : m < 4) : (dir (4*j+m)).val = m := by
  change (4*j+m)%4 = m
  omega

theorem within_round (j : ℕ)
    (a : Defect (S.level (4*j)) (stream S U (4*j)) (amount j/120)) (m : ℕ) (hm : m ≤ 4) :
    Fits (S.level (4*j+m)) (stream S U (4*j+m)) (amount j) m := by
  induction m with
  | zero => exact begin_round a
  | succ m ih =>
    rw [← Nat.add_assoc,stream_next,Sites.level]
    exact advance_round (amount_bounds j) (schedule j m (by omega)) (ih (by omega))

theorem round_bound (h : Defect S U (1/120)) (j : ℕ) :
    Defect (S.level (4*j)) (stream S U (4*j)) (amount j/120) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,stream_zero,Sites.level,amount,pow_zero]
    exact h
  | succ j ih =>
    rw [Nat.mul_succ,amount_next]
    exact complete_round (amount_bounds j).1 (within_round S U j ih 4 le_rfl)

theorem all_steps (h : Defect S U (1/120)) (m : ℕ) :
    Defect (S.level m) (stream S U m) (amount (m/4)/96) := by
  have h₀ := round_bound S U h (m/4)
  have hm : m%4 ≤ 4 := by omega
  have k := middle (amount_bounds (m/4)).1 hm (within_round S U (m/4) h₀ (m%4) hm)
  rw [Nat.div_add_mod] at k
  exact k

end LatticeLinks

#print axioms LatticeLinks.stream_zero
#print axioms LatticeLinks.stream_next
#print axioms LatticeLinks.amount_bounds
#print axioms LatticeLinks.amount_next
#print axioms LatticeLinks.schedule
#print axioms LatticeLinks.within_round
#print axioms LatticeLinks.round_bound
#print axioms LatticeLinks.all_steps
