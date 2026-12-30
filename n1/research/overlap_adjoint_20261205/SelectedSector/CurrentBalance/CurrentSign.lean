import SelectedSector.CurrentSpacing

/-! The two cutoff limits are on the same subsequence. The constants and the onset of the current estimates depend only on the deficit ceiling. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open GoT LatticeGap.Xi LatticeDag.BoundsSplit
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

def currentAt (D : Notes (fam.tr x)) (i : ℕ) (c : ℕ → ℕ) (B C : ℝ) : Prop :=
  positivePlane D i ∧ ∃ b : ℕ → ℕ, StrictMono b ∧
    ∃ L : WardRead D i (c ∘ b), 1 ≤ B*L.a ∧ Nonempty (CurrentRead L (currentScale i) C)

variable {j l : ℕ} (mesh : Lattices fam j l) {B C : ℝ}
    {D : Notes (fam.tr x)}

include mesh in
theorem negative_bound (hi : 7 ≤ i) (hc : StrictMono c) (lim : LimitsAt S x i c H r e)
    (hb : 0 ≤ B) (hC : 0 ≤ C) (src : currentAt D i c B C) :
    -e ≤ B*currentError C / currentScale i := by
  obtain ⟨rp,b,mono,L,ha,⟨R⟩⟩ := src
  obtain ⟨hu,room⟩ := scale_fits mesh x hi
  exact CurrentRead.energy_bound L R (hc.comp mono) hC hu room rp (limits_thin lim mono) hb ha

def boundedCurrents (S : Disk fam) (D : ∀ x, Notes (fam.tr x)) : Prop :=
  ∀ K : ℝ, ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
    ∀ᶠ i in atTop, ∀ x ∈ Ioo fam.lo fam.hi, ∀ c, StrictMono c → ∀ H r e,
      LimitsAt S x i c H r e → H ≤ K → currentAt (D x) i c B C

include mesh in
theorem energy_nonneg_of_currents {D : ∀ x, Notes (fam.tr x)}
    (source : boundedCurrents S D) : EnergyNonneg S := by
  intro K ε he
  obtain ⟨B,C,hb,hC,src⟩ := source K
  have lim : Tendsto (fun _ : ℕ => B*currentError C) atTop (𝓝 (B*currentError C)) := tendsto_const_nhds
  have small := lim.div_atTop scale_large
  filter_upwards [src,eventually_ge_atTop 7,small.eventually (ge_mem_nhds he)]
    with i h hi hs x hx c hc H r e lim low
  exact (negative_bound mesh hi hc lim hb hC (h x hx c hc H r e lim low)).trans hs

#print axioms XuGap.SelectedSector.currentAt
#print axioms XuGap.SelectedSector.negative_bound
#print axioms XuGap.SelectedSector.boundedCurrents
#print axioms XuGap.SelectedSector.energy_nonneg_of_currents
end XuGap.SelectedSector
