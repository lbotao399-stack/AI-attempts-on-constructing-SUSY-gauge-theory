import SelectedSector.FluxChain
import SelectedSector.FluxCompact
import SelectedSector.UnmarkedPatch

/-! Vacuum energy Lemma 3. The side, rows, approximation
and error law can be chosen at the individual real coupling and
period. These choices are not passed through the compact cover. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {i k N : ℕ}

open MagneticGrid

def blockedPatch (S : Disk fam) (δ : ℝ) (i : ℕ) : Prop :=
  ∃ T : MagneticScales, letI : NeZero T.n := ⟨T.hn.ne'⟩
    ∃ z : ∀ N, Chain ((fam.tr δ).size i N) T.n,
      flatPatch T (fun N => fluxBlocked S δ i N (z N))

theorem blocked_floor {δ : ℝ} (p : blockedPatch S δ i) :
    ∃ b > 0, ∀ᶠ N in atTop, b ≤ Real.exp (-S.w δ i N) * ZP fam δ i N := by
  obtain ⟨T,z,ht⟩ := p
  letI : NeZero T.n := ⟨T.hn.ne'⟩
  have law := fun N => flux_blocked_law S δ i N (z N)
  obtain ⟨b,hb,h⟩ := flat_patch_lower ht (fun N => (law N).1) (fun N => (law N).2.1)
  refine ⟨b,hb,?_⟩
  filter_upwards [h] with N hN
  exact hN.trans_eq (law N).2.2

theorem blocked_boxes (size : PartitionSize S)
    (p : ∀ i < k, ∀ δ ∈ fam.I, blockedPatch S δ i) : SmallBoxes S k :=
  (small_boxes_iff_pointwise size).mpr fun i hi δ hδ => blocked_floor (p i hi δ hδ)

#print axioms XuGap.SelectedSector.blockedPatch
#print axioms XuGap.SelectedSector.blocked_floor
#print axioms XuGap.SelectedSector.blocked_boxes
end XuGap.SelectedSector
