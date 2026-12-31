import SeaDisk.Comparison

/-! Stochastic monotonicity is a finite two-copy identity and needs no derivative under a gauge integral. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

theorem weighted_monotone {s : Finset ℕ} {f g F : ℕ → ℝ}
    (h : ∑ i ∈ s, f i = 1) (e : ∑ i ∈ s, g i = 1)
    (w : ∀ i j, 0 ≤ (F j - F i) * (f i * g j - f j * g i)) :
    ∑ i ∈ s, F i * f i ≤ ∑ i ∈ s, F i * g i := by
  have a : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (f i * (F j * g j) - g i * (F j * f j) - (F i * f i) * g j + (F i * g i) * f j) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    linarith only [w i j]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,h,e,mul_one,one_mul] at a
  linarith only [a]

theorem ordered_law (hn : Even n) (p : 0 ≤ t) (q : t ≤ m)
    (e : denominator (n:=n) β t ≠ 0) (f : denominator (n:=n) β m ≠ 0)
    {F : ℕ → ℝ} (hf : Monotone F) :
    ∑ j ∈ range (pairCount n+1), F j * probAt n β t j ≤
      ∑ j ∈ range (pairCount n+1), F j * probAt n β m j :=
  weighted_monotone (prob_sum hn p e) (prob_sum hn (p.trans q) f) (cross_signed n β p q hf)

theorem soft_increasing (tr : Trajectory) (i N : ℕ) (p : 0 < t) (q : t ≤ m) (b : m ≤ 1) :
    softCount tr i N t ≤ softCount tr i N m := by
  rw [soft_mean tr i N p (q.trans b),soft_mean tr i N (p.trans_le q) b]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact ordered_law (tr.lattice i N).even p.le q
    (norm_pos_iff.mp (size_positive tr i N p (q.trans b)))
    (norm_pos_iff.mp (size_positive tr i N (p.trans_le q) b))
    (show Monotone (fun j : ℕ => (j:ℝ)) from fun _ _ h => Nat.cast_le.mpr h)

#print axioms SeaDisk.weighted_monotone
#print axioms SeaDisk.ordered_law
#print axioms SeaDisk.soft_increasing

end SeaDisk
end
