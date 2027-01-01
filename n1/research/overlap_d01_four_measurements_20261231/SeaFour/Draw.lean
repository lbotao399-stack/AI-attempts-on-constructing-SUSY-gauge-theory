import SeaMeasured.Result

/-! Two copies per selected block, including the true kernel. Height one costs no copy. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c d t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
def Available (U : Config n) (c d : ℝ) : Prop :=
  c = 0 → d = 0 → 4 ≤ copies U 0

def Withdraw (U : Config n) (c d : ℝ) (S : Finset (Slot n)) : Prop :=
  ∀ m : ℝ, (∏ i ∈ S, level (energyEigen U i) m) =
    SeaRows.cost m c ^ 2 * SeaRows.cost m d ^ 2

theorem selections {k : ℕ} (h : k ≤ copies U c) :
    ∃ S : Finset (Slot n), (∀ i ∈ S, energyEigen U i = c^2) ∧
      ∀ m : ℝ, (∏ i ∈ S, level (energyEigen U i) m) = SeaRows.cost m c ^ k := by
  unfold copies at h
  obtain ⟨S,s,l⟩ := Finset.exists_subset_card_eq h
  have z (i) (hi : i ∈ S) : energyEigen U i = c^2 := (Finset.mem_filter.mp (s hi)).2
  refine ⟨S,z,fun m => ?_⟩
  rw [Finset.prod_congr (s₁:=S) (s₂:=S) (g:=fun _ => level (c^2) m) rfl
    (fun i hi => congrArg (fun u => level u m) (z i hi)), Finset.prod_const,l,cost_eq]

include a hc in
theorem take_two :
    ∃ S : Finset (Slot n), (∀ i ∈ S, energyEigen U i = c^2) ∧
      ∀ m : ℝ, (∏ i ∈ S, level (energyEigen U i) m) = SeaRows.cost m c ^ 2 := by
  rcases (height_unit (show Active β U 1 from ⟨a,one_pos,le_rfl⟩) hc).eq_or_lt with p|p
  · subst c
    refine ⟨∅,by simp,fun m => ?_⟩
    rw [Finset.prod_empty, cost_eq]
    simp [level]
  exact selections (low_copies a hc p)

#print axioms XuGap.SeaFour.Available
#print axioms XuGap.SeaFour.Withdraw
#print axioms XuGap.SeaFour.selections
#print axioms XuGap.SeaFour.take_two

end XuGap.SeaFour
