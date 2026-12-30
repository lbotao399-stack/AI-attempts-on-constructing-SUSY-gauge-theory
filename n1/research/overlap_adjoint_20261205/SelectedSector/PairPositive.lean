import SelectedSector.PairExperiment
import SelectedSector.PrimaryCommon

/-! The lower bound needs a finite one-sided comparison only.
No equality of the A and P laws or of their denominators is used.
Neither the comparison nor the mass error refers to the unknown
continuum value. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [CompleteSpace H]
variable {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀] {D₀ : Variations S V₀}
    {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    (R : Primary D₀ W L J) [Countable J]

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP}
    {I₀ : Labels b q (originalFZLowerBar851 R.q R.c)} {X₀ : Sites} {g : G}

open NativeGWActualPair9OrderedFixedSource947 NativeGWActualPair9OrderedSharedHistory947
open NativePairActualVacuumSource947
variable {Y₀ J₁ P₁ P₂ Period Cutoff : Type*} [TopologicalSpace Y₀] [MeasurableSpace Y₀]
    [Fintype J₁] [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    {μ : Measure Y₀} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {patch : Set Y₀} {n : ℕ} [NeZero n] {S₂ : ActualPair9FixedRoster μ patch n J₁}
variable (H₀ : History S₂ P₁ P₂ Period Cutoff)

variable (E₀ : Schedule H₀.p H₀.c) (T₀ : Period → Cutoff → Table W)
    {a : OriginalRealCompactTest} {s : W}

theorem Primary.positive (hc : ∀ j, originalFZLowerBar851 R.q R.c j s = 0)
    (ha : (∫ x, a.val x) = 1) (u : Correlations R.fields s I₀ P g X₀)
    (z : SlabLimits R.M R.Ω H₀.p H₀.c (R.samples E₀ T₀))
    (w : Slabs) (hm : R.agree E₀ T₀ (w.pair (false,s)))
    {θ : ℝ} (ht : 0 < θ)
    (hb : H₀.margin (fun d t => R.massless E₀ T₀ d t (w.pair (false,s))) θ) :
    θ * (S₂.lowerMargin / vacuumCeiling H₀.Cv S₂.x n) ≤ H₀.mass * ξ.re ∧
      0 < H₀.mass ∧ 0 < ξ.re := by
  obtain ⟨Λ,m,⟨C⟩⟩ := R.common
  letI := m
  have hv := u.measured (C:=C) R.tags hc ha
  have he := R.experiment E₀ T₀ w z (R.tags.chiral s hc) hv
  exact H₀.margin_lower ht hb (H₀.transfer he hm)

#print axioms XuGap.SelectedSector.Primary.positive
end XuGap.SelectedSector
