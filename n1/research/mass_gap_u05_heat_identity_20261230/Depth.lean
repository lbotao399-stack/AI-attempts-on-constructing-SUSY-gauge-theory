import ThermalWords.LocalAction

/-! A degree linear in heat time reduces the logarithmic error to five times the number of pairs times exp(−u). -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open XuGap.ActualU1SourceWellDefinedU01
variable {d k : ℕ} {x y : Site n} {V : Config n}

def deep (u : ℝ) (d : ℕ) := 16*u ≤ (d:ℝ)

theorem radius_pow (h : deep u d) : radius^(d+1) ≤ Real.exp (-2*u) := by
  have a : radius ≤ Real.exp (-1/8) := by
    unfold radius
    linarith [Real.add_one_le_exp (-1/8)]
  refine (pow_le_pow_left₀ (show 0 ≤ radius by norm_num [radius]) a (d+1)).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  unfold deep at h
  push_cast
  linarith

theorem deep_bound (hu : 0 ≤ u) (hd : deep u d) (n : ℕ) :
    logBudget n d u ≤ 5 * (pairCount n:ℝ) * Real.exp (-u) := by
  have a := mul_le_mul_of_nonneg_right (show u ≤ Real.exp u by linarith [Real.add_one_le_exp u])
    (Real.exp_pos (-2*u)).le
  rw [← Real.exp_add,show u+ -2*u = -u by ring] at a
  have b := (mul_le_mul_of_nonneg_left (radius_pow hd) hu).trans a
  rw [logBudget, mul_comm 5,mul_assoc (pairCount n:ℝ) 5]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem enough_degree (u : ℝ) : ∀ᶠ d in atTop, 1 ≤ d ∧ deep u d := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ⌈16*u⌉₊] with d hd hd'
  exact ⟨hd,(Nat.ceil_le.mp hd')⟩

#print axioms ThermalWords.deep
#print axioms ThermalWords.radius_pow
#print axioms ThermalWords.deep_bound
#print axioms ThermalWords.enough_degree

end ThermalWords
end
