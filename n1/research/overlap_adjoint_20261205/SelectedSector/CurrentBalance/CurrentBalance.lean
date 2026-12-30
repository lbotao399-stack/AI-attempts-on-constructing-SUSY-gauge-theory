import SelectedSector.CurrentGrowth
import SelectedSector.PulseSample

/-! At a fixed deficit ceiling one calibration depth works for all large periods. The cell, current labels and finite tests may vary. Only the initial calibration cost and the physical pulse bounds must be uniform. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

def measuredPulses (S : Disk fam) (D : ∀ x, Notes (fam.tr x)) (l : ℕ) : Prop :=
  ∀ A : ℝ, ∃ n : ℕ, ∃ G b : ℝ, 0 < G ∧ 0 ≤ b ∧
    ∀ᶠ i in atTop, ∀ x ∈ Ioo fam.lo fam.hi, ∀ c, StrictMono c → ∀ H r, 0 < r → H ≤ A →
      Tendsto (fun j => Real.exp (-S.w x i (c j)) * ZA fam x i (c j)) atTop
        (𝓝 (Real.exp (-(S.L i^4*H)))) →
      Tendsto (fun j => ratio ((fam.tr x).size i (c j)) ((fam.tr x).β i (c j))) atTop (𝓝 r) →
      ∃ d : ℕ → ℕ, StrictMono d ∧ ∃ q t : ℕ, ∃ K C : ℝ,
        ∃ P : CurrentSample S (D x) i q t n (c ∘ d) (3^l) K C G, Nonempty (PulseSample P b)

theorem measuredPulses.bounded {D : ∀ x, Notes (fam.tr x)} {l : ℕ}
    (w : measuredPulses S D l) : boundedCurrents S D := by
  intro A
  obtain ⟨n,G,b,hg,hb,src⟩ := w A
  let L := (3:ℝ)^l
  refine ⟨G*(L^2)^n,b,by unfold L; positivity,hb,?_⟩
  filter_upwards [src] with i h x hx c hc H r e lim low
  obtain ⟨d,hd,q,t,K,C,P,⟨W⟩⟩ := h x hx c hc H r lim.pos low lim.vacuum lim.ratio
  exact pulse_sample_at P W hd

def currentMeasurements (S : Disk fam) (D : ∀ x, Notes (fam.tr x)) (l : ℕ) : Prop :=
  measuredPulses S D l ∧ ∀ M : ℝ, 0 ≤ M → lowerDeficit S M → measuredCells S D l M

theorem energy_of_measurements {D : ∀ x, Notes (fam.tr x)} {j l : ℕ}
    (mesh : Lattices fam j l) (size : PartitionSize S)
    (src : currentMeasurements S D l) : EnergyGrowth S ∧ EnergyNonneg S := by
  obtain ⟨M,hm,hf⟩ := deficit_floor size
  exact ⟨energy_growth_of_currents mesh hm hf (src.2 M hm hf),
    energy_nonneg_of_currents mesh src.1.bounded⟩

#print axioms XuGap.SelectedSector.measuredPulses
#print axioms XuGap.SelectedSector.measuredPulses.bounded
#print axioms XuGap.SelectedSector.currentMeasurements
#print axioms XuGap.SelectedSector.energy_of_measurements
end XuGap.SelectedSector
