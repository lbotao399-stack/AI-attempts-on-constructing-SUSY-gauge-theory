import SelectedSector.TwistDense
import SelectedSector.TwistComparison

/-! One list works simultaneously for all periods. The list can
be chosen before the disk estimates or any auxiliary integrals. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy
variable {H : EveryDepth} {S : Disk H.interval.family} {i k N : ℕ}

def EveryDepth.twistAt (H : EveryDepth) (S : Disk H.interval.family) (i : ℕ) (δ : ℝ) := Nonempty
  (TwistComparison H i (fun N => (H.interval.family.tr δ).β i N)
    (fun N => S.F i N δ) (fun N => S.FP i N δ))

theorem twist_point (size : PartitionSize S) {δ : ℝ} (hδ : δ ∈ H.interval.family.I)
    (p : H.twistAt S i δ) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ N in atTop, (S.FP i N δ).re ≤ (S.F i N δ).re + r := by
  obtain ⟨t⟩ := p
  obtain ⟨M,hM⟩ := size
  have hd : (δ : ℂ) ∈ Metric.ball (0:ℂ) S.R := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [S.pos,S.lo,S.hi,hδ.1,hδ.2]
  exact t.error (fun N => (H.interval.family.tr δ).β_nonneg i N)
    (Eventually.of_forall fun N => ((hM i N).2.2 _ hd).2) hr

theorem countable_twist (H : EveryDepth) :
    ∃ T : Set ℝ, T ⊆ H.interval.family.I ∧ T.Countable ∧ H.interval.family.I ⊆ closure T ∧
    ∀ S : Disk H.interval.family, PartitionSize S → (∀ i, ∀ δ ∈ T, H.twistAt S i δ) →
    TwistBound S ∧ ∀ i, ∀ ε > 0, ∀ᶠ N in atTop, ∀ z ∈ H.interval.family.I,
      (S.FP i N z).re ≤ (S.F i N z).re + ε := by
  obtain ⟨T,sub,c,d⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace H.interval.family.I).exists_countable_dense_subset
  refine ⟨T,sub,c,d,fun S size h => ?_⟩
  have ht := fun i y hy => twist_point size (sub hy) (h i y hy)
  exact ⟨twist_from_dense size d ht,fun i _ he => twist_dense size d (ht i) he⟩

#print axioms XuGap.SelectedSector.EveryDepth.twistAt
#print axioms XuGap.SelectedSector.twist_point
#print axioms XuGap.SelectedSector.countable_twist
end XuGap.SelectedSector
