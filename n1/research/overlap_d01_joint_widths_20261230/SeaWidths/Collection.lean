import SeaWidths.Weighted

/-! One family of paths for each occurrence of a root. The signed estimates are requested at color zero only. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
    {ι κ : Type*} {T : Roster s.reference.geometry.n ι κ} {W : ℝ}
    {B r : ι → ℕ} {P : ι → ℝ}

structure Collection (s : ActualU1ResidualStage) {ι κ : Type*}
    (T : Roster s.reference.geometry.n ι κ) (B r : ι → ℕ) (P : ι → ℝ) (W : ℝ) : Prop where
  weight : ∑ i ∈ T.roots, ‖T.outer i‖^2 ≤ W * s.reference.spacing
  inner : ∀ i ∈ T.roots, ∑ j ∈ T.within i, ‖T.inner i j‖^2 ≤ 1
  sites : ∀ i ∈ T.roots, occupancy (T.within i) (fun j => (T.ways i j).stop) (B i)
  lifts : ∀ i ∈ T.roots, ∀ j ∈ T.within i, monotone (T.ways i j).path
  stretch : ∀ i ∈ T.roots, 4 ≤ r i
  positive : ∀ i ∈ T.roots, 0 ≤ P i
  signed : ∀ i ∈ T.roots, PerPair s (T.key i).1 (T.within i) (T.ways i) (r i) (P i)

def component {n : ℕ} [NeZero n] (T : Roster n ι κ) (i : ι) : Config n → Row n :=
  packet (T.key i) (T.within i) (T.inner i) (T.ways i)

theorem comp_cont {n : ℕ} [NeZero n] (T : Roster n ι κ) (i : ι) :
    Continuous (component T i) := packet_cont _ _ _

theorem comp_root {n : ℕ} [NeZero n] (T : Roster n ι κ) (i : ι) :
    Rooted (T.key i) (component T i) := packet_root _ _ _

def item (s : ActualU1ResidualStage) (B r : ι → ℕ) (P : ι → ℝ) (i : ι) : ℝ :=
  cap s.reference.geometry.n (B i) (r i * depth s.reference.spacing)
    (P i) (P i * s.reference.spacing^8)

include hs in
theorem item_bound (h : Collection s T B r P W) (i : ι) (hi : i ∈ T.roots) :
    budget s (component T i) ≤ item s B r P i :=
  one_root hs (h.signed i hi) (h.positive i hi) (h.stretch i hi) (h.lifts i hi)
    (h.sites i hi) (h.inner i hi) (T.key i).2

include hs in
theorem joint_groups (h : Collection s T B r P W) :
    budget s (assembled T) ≤ grouped T.roots T.key
      (fun i => ‖T.outer i‖ * Real.sqrt (item s B r P i)) :=
  grouped_le hs T.roots (comp_cont T) (fun i _ => comp_root T i) T.outer (item_bound hs h)

#print axioms XuGap.SeaWidths.Collection
#print axioms XuGap.SeaWidths.component
#print axioms XuGap.SeaWidths.comp_cont
#print axioms XuGap.SeaWidths.comp_root
#print axioms XuGap.SeaWidths.item
#print axioms XuGap.SeaWidths.item_bound
#print axioms XuGap.SeaWidths.joint_groups

end XuGap.SeaWidths
