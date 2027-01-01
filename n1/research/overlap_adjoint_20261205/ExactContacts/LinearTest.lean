import ExactContacts.LogTest
import ExactContacts.UniformTable

/-!
# The full one-period problem requires only one linear-depth polynomial on sparse escaping paths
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

theorem linear_test :
    ∃ k : ℕ, 0 < k ∧ ∀ (tr : Trajectory) (i : ℕ) (d : ℕ → ℕ),
      (∀ᶠ N in atTop, k*sites tr i N ≤ d N) →
      let F := fun N => finiteMoment (tr.size i N) (tr.β i N) (d N)
      (Test tr i F ↔ Exclusion tr i) ∧
      (Test tr i F ↔ AllAbsolute tr i) ∧
      (Test tr i F ↔ BareTest tr i) ∧
      (Test tr i F ↔ SeaDisk.Regular tr i) ∧
      (Test tr i F ↔ SeaDisk.Uniform tr i) := by
  obtain ⟨k,p,h⟩ := accurate_table
  refine ⟨k,p,fun tr i d a => ?_⟩
  intro F
  obtain ⟨e,_,w,b,u,r⟩ := SeaDisk.equivalence tr i
  have t : Test tr i F ↔ Dyadic tr i := by
    apply table_iff
    filter_upwards [a,coupling_window tr i] with N g q
    intro j _
    exact ((h (tr.lattice i N) _ (tr.β_nonneg i N) q 0 (d N) g).2.2 j).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
  exact ⟨t.trans e,t.trans w,t.trans b,t.trans u,t.trans r⟩

end ExactContacts.Volume
