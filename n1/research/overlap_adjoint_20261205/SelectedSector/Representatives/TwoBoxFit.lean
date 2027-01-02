import SelectedSector.MatchedBare
import SelectedSector.AnchoredFamily
import LatticeDag.Split.Lattice

/-! The coupling clause left after the explicit lattices in #2011.
The window uses the stationary coefficients and the correction budget.
It places no assumption on the fitted shift itself. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

open ActualFiniteSU2OverlapU01 ActualU03TrajectoryPacket948
variable {tr : Trajectory} (A : FitInterval tr)

theorem FitInterval.couplingShift (l K : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (align : ∀ i N, AlignedLevels (A.pack (i+l*K) N) (A.pack i (N+K)))
    (window : ∀ i N, ∃ d B : ℝ,
      |(∑ j ∈ Finset.range K, ((A.pack i (N+K)).m j).re) + d| ≤ B ∧
      1 ≤ d-B-(∑ j ∈ Finset.range K, (A.pack i (N+K)).d j) ∧
      d+B+(∑ j ∈ Finset.range K, (A.pack i (N+K)).d j) ≤ C) :
    CouplingShift A.family l K C := by
  intro i N δ hδ
  change δ ∈ Icc (A.lo+C) A.hi at hδ
  have sub : Icc (δ-C) δ ⊆ Icc A.lo A.hi :=
    Icc_subset_Icc (by linarith only [hδ.1]) hδ.2
  have mem : δ ∈ Icc A.lo A.hi := sub (right_mem_Icc.mpr (sub_le_self _ hC))
  obtain ⟨d,B,hr,hl,hu⟩ := window i N
  obtain ⟨t,ht,_,he⟩ := (align i N).shift A.κ (A.centered i (N+K))
    (A.realCorrection i (N+K)) hC (A.room _ _ δ mem)
    (fun t ht => A.room _ _ t (sub ht)) hr hl hu
  rw [A.agree _ _ _ mem,A.agree _ _ _ (sub ht)] at he
  exact ⟨t,ht,Complex.ofReal_injective he⟩

theorem FitInterval.twoBoxes {j l K : ℕ} (lattice : Lattices A.family j l) (hK : 0 < K)
    {C : ℝ} (hC : 0 ≤ C)
    (align : ∀ i N, AlignedLevels (A.pack (i+l*K) N) (A.pack i (N+K)))
    (window : ∀ i N, ∃ d B : ℝ,
      |(∑ j ∈ Finset.range K, ((A.pack i (N+K)).m j).re) + d| ≤ B ∧
      1 ≤ d-B-(∑ j ∈ Finset.range K, (A.pack i (N+K)).d j) ∧
      d+B+(∑ j ∈ Finset.range K, (A.pack i (N+K)).d j) ≤ C) :
    TwoBoxes A.family (l*K) K C :=
  lattice.twoBoxes hK (A.couplingShift l K hC align window)

#print axioms XuGap.SelectedSector.FitInterval.couplingShift
#print axioms XuGap.SelectedSector.FitInterval.twoBoxes
end XuGap.SelectedSector
