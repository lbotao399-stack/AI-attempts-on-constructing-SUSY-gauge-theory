import SelectedSector.IntervalPrices
import SelectedSector.ConsecutiveMoments
import SelectedSector.FluxCompact

/-! Use the actual compensated magnetic moments, with either a
finite positive series or a two-moment minorant. The lower
threshold may depend on the fixed real argument. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {fam : CouplingFamily} (S : Disk fam) (i N : ℕ) (δ : ℝ) {k : ℕ}

def magneticFactor :=
  Real.exp (-S.w δ i N) * wilsonConstant fam i N δ

theorem magneticFactor_pos : 0 < magneticFactor S i N δ :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

def partialFloor :=
  magneticFactor S i N δ * (endpointP fam i N).truncated 0
    (endpointOrder fam i N (by norm_num : (0:ℝ) < 1/2)) (endpointStep fam i N δ)

theorem partialFloor_bounds (hδ : δ ∈ fam.I) :
    (Real.exp (-S.w δ i N) * ZP fam δ i N)/2 ≤ partialFloor S i N δ ∧
    partialFloor S i N δ ≤ Real.exp (-S.w δ i N) * ZP fam δ i N := by
  obtain ⟨lo,hi⟩ := endpoint_interval fam i N hδ
  have cut := Nat.find_spec (cutoff_exists (endpointStep fam i N fam.lo)
    ((fam.tr fam.lo).size i N) (by norm_num : (0:ℝ) < 1/2))
  have h := (endpointP fam i N).partial_relative 0 _ lo hi cut
  rw [PlaquetteLaw.reading_zero] at h
  rw [partialFloor,endpoint_P,←mul_assoc,←magneticFactor]
  have hp := (magneticFactor_pos S i N δ).le
  constructor
  · have := mul_le_mul_of_nonneg_left h hp
    unfold endpointOrder
    linarith only [this]
  · rw [←PlaquetteLaw.reading_zero]
    exact mul_le_mul_of_nonneg_left ((endpointP fam i N).partial_interval 0 _ lo).1 hp

theorem small_boxes_moments (size : PartitionSize S) :
    SmallBoxes S k ↔ ∀ i < k, ∀ δ ∈ fam.I, ∃ b > 0, ∀ᶠ N in atTop,
      b ≤ partialFloor S i N δ := by
  rw [small_boxes_iff_pointwise size]
  constructor
  · intro h i hi δ hδ
    obtain ⟨b,hb,ht⟩ := h i hi δ hδ
    exact ⟨b/2,half_pos hb,ht.mono fun N hN =>
      (div_le_div_of_nonneg_right hN (by norm_num : (0:ℝ) ≤ 2)).trans
        (partialFloor_bounds S i N δ hδ).1⟩
  · intro h i hi δ hδ
    obtain ⟨b,hb,ht⟩ := h i hi δ hδ
    exact ⟨b,hb,ht.mono fun N hN => hN.trans (partialFloor_bounds S i N δ hδ).2⟩

def magneticProbe (b : ℝ) : Prop :=
  ∃ j : ℕ, ∃ a > (0:ℝ), (endpointP fam i N).moment (j+1) = a*(endpointP fam i N).moment j ∧
    a^j * b ≤ magneticFactor S i N δ *
      (Real.exp (endpointStep fam i N δ * a) * (endpointP fam i N).moment j)

theorem small_boxes_probe (size : PartitionSize S)
    (tests : ∀ i < k, ∀ δ ∈ fam.I, ∃ b > 0, ∀ᶠ N in atTop, magneticProbe S i N δ b) :
    SmallBoxes S k := by
  apply (small_boxes_iff_pointwise size).mpr
  intro i hi δ hδ
  obtain ⟨b,hb,ht⟩ := tests i hi δ hδ
  refine ⟨b,hb,?_⟩
  filter_upwards [ht] with N h
  obtain ⟨j,a,ha,match',price⟩ := h
  have e := (endpointP fam i N).calibrated_lower (endpointStep fam i N δ) j ha match'
  rw [endpoint_P,←mul_assoc,←magneticFactor]
  apply le_of_mul_le_mul_left _ (pow_pos ha j)
  rw [mul_left_comm]
  exact price.trans (mul_le_mul_of_nonneg_left e (magneticFactor_pos S i N δ).le)

#print axioms XuGap.SelectedSector.magneticFactor
#print axioms XuGap.SelectedSector.magneticFactor_pos
#print axioms XuGap.SelectedSector.partialFloor
#print axioms XuGap.SelectedSector.partialFloor_bounds
#print axioms XuGap.SelectedSector.small_boxes_moments
#print axioms XuGap.SelectedSector.magneticProbe
#print axioms XuGap.SelectedSector.small_boxes_probe
end XuGap.SelectedSector
