import OddVacuum.Size
import SeaDisk.WindowParity

/-! Only fixed orders are needed. The capacity inequality holds eventually on each individual period, without a uniform cutoff in the period. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
namespace OddVacuum

/-- Reserve one more step to bound the locally optimized mass by one. -/
def Slack (n j : ℕ) : Prop := 2*(j:ℝ)+2 ≤ capacity n

theorem Slack.le {n j : ℕ} (h : Slack n j) : (j:ℝ) ≤ capacity n := by
  unfold Slack at h
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem available (tr : Trajectory) (i j : ℕ) :
    ∀ᶠ N in atTop, EvenBox (tr.size i N) ∧ Slack (tr.size i N) j := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((199/12:ℝ)*(2*(j:ℝ)+2))
  filter_upwards [fine tr i (max k 4)] with N h
  have g := (le_max_right k 4).trans h
  have b := (le_max_left k 4).trans h
  have e : Even (tr.size i N) := (tr.lattice i N).even
  constructor
  · obtain ⟨l,hl⟩ := e
    exact ⟨g,by omega⟩
  · have p : 1 ≤ (tr.size i N:ℝ) := by exact_mod_cast (show 1 ≤ tr.size i N by omega)
    have t : (tr.size i N:ℝ) ≤ (tr.size i N:ℝ)^4 := by
      simpa using pow_le_pow_right₀ p (by decide : 1 ≤ (4:ℕ))
    unfold Slack capacity
    linarith [hk.trans_le (Nat.cast_le.mpr b)]

end OddVacuum

#print axioms OddVacuum.Slack.le
#print axioms OddVacuum.available
