import SelectedSector.Aggregate
import XuGap.NativeGWActualWardSector947

/-! The same marked and vacuum laws at every retained regulator.
The common compensator is removed only after bounding the actual
marked integral from below and the vacuum integral from above. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2600000

open NativeGWActualPair9OrderedFixedSource947 NativeGWActualPair9OrderedSharedHistory947
open NativePairActualVacuumSource947
variable {X J₀ P₁ P₂ Period Cutoff : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [Fintype J₀] [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {patch : Set X} {n : ℕ} [NeZero n] {S₀ : ActualPair9FixedRoster μ patch n J₀}

structure History (S₀ : ActualPair9FixedRoster μ patch n J₀)
    (P₁ P₂ Period Cutoff : Type*) [Fintype P₁] [DecidableEq P₁] [Fintype P₂]
    [DecidableEq P₂] where
  p : Filter Period
  period : p.NeBot
  c : Period → Filter Cutoff
  cutoff : ∀ D, (c D).NeBot
  Ω : Period → Cutoff → Type*
  [sigma : ∀ D t, MeasurableSpace (Ω D t)]
  k : Period → Cutoff → ℕ
  Z : Period → Cutoff → ℝ
  u : Period → Cutoff → ℝ
  N : J₀ → Period → Cutoff → ℝ
  flat : Set X
  hflat : MeasurableSet flat
  opened : IsOpen flat
  nonempty : flat.Nonempty
  Cv : ℝ
  cv : ℝ
  d : ℝ
  hcv : 0 < cv
  hd : 0 < d
  shared : ∀ᶠ D in p, ∀ᶠ t in c D,
    Nonempty (ActualPair9SharedRawSourceAt S₀ flat Cv cv (k D t) P₁ P₂ (Ω D t)
      (fun i => Real.exp (-(u D t))*N i D t) (Real.exp (-(u D t))*Z D t))
  fMass : J₀ → ℝ
  gMass : J₀ → ℝ
  hf : ∀ i, 0 ≤ fMass i
  hg : ∀ i, 0 ≤ gMass i

variable (H₀ : History S₀ P₁ P₂ Period Cutoff)

def History.mass : ℝ := ∑ i, H₀.d^8 * H₀.fMass i * H₀.gMass i

def History.reading (D : Period) (t : Cutoff) : ℝ := ∑ i, H₀.N i D t / H₀.Z D t

omit [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ] in
theorem History.nonneg : 0 ≤ H₀.mass :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (pow_nonneg H₀.hd.le _) (H₀.hf i))
    (H₀.hg i)

theorem History.finite : ∀ᶠ D in H₀.p, ∀ᶠ t in H₀.c D, 0 < H₀.Z D t ∧
    S₀.lowerMargin / vacuumCeiling H₀.Cv S₀.x n ≤ H₀.reading D t := by
  letI := H₀.sigma
  filter_upwards [H₀.shared] with D hD
  filter_upwards [hD] with t ht
  obtain ⟨T⟩ := ht
  have hv := ActualPairVacuumSource.bounds H₀.hflat H₀.opened H₀.nonempty H₀.hcv T.vacuum
  have hz : 0 < H₀.Z D t := pos_of_mul_pos_right hv.1 (Real.exp_pos _).le
  have hm := ActualPair9CutoffSource.lower S₀ T.marked
  rw [←Finset.mul_sum] at hm
  refine ⟨hz,?_⟩
  have hC := hv.1.trans_le hv.2
  rw [History.reading,←Finset.sum_div,div_le_div_iff₀ hC hz]
  apply (mul_le_mul_left (Real.exp_pos (-(H₀.u D t)))).mp
  rw [←mul_assoc,mul_comm _ S₀.lowerMargin,mul_assoc,←mul_assoc _ (∑ i, H₀.N i D t)]
  exact (mul_le_mul_of_nonneg_left hv.2 S₀.lowerMargin_pos.le).trans
    (mul_le_mul_of_nonneg_right hm hC.le)

#print axioms XuGap.SelectedSector.History
#print axioms XuGap.SelectedSector.History.mass
#print axioms XuGap.SelectedSector.History.reading
#print axioms XuGap.SelectedSector.History.nonneg
#print axioms XuGap.SelectedSector.History.finite
end XuGap.SelectedSector
