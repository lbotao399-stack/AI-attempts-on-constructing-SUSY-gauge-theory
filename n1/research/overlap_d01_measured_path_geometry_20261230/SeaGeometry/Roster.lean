import SeaGeometry.Cutoff

/-! One width and one path type. Root weights include the physical square root of the spacing. Relative endpoint weights use counting norm. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {ι κ : Type*}

structure Roster (n : ℕ) [NeZero n] (ι κ : Type*) where
  roots : Finset ι
  key : ι → Label n
  outer : ι → ℂ
  within : ι → Finset κ
  inner : ι → κ → ℂ
  ways : ∀ i, κ → Route (key i).1

variable {n : ℕ} [NeZero n]

def assembled (T : Roster n ι κ) : Config n → Row n :=
  ∑ i ∈ T.roots, T.outer i • packet (T.key i) (T.within i) (T.inner i) (T.ways i)

theorem assembled_cont (T : Roster n ι κ) : Continuous (assembled T) := by
  classical
  have e : assembled T = fun U => ∑ i ∈ T.roots, T.outer i •
      packet (T.key i) (T.within i) (T.inner i) (T.ways i) U := by
    ext U
    simp only [assembled,Finset.sum_apply,Pi.smul_apply]
  rw [e]
  exact continuous_finset_sum T.roots (fun i _ =>
    continuous_const.smul (packet_cont (k:=T.key i) (T.within i) (T.inner i) (T.ways i)))

structure Plan (T : Roster n ι κ) (B : ℕ) (W a : ℝ) : Prop where
  labels : Function.Injective T.key
  weight : ∑ i ∈ T.roots, ‖T.outer i‖^2 ≤ W * a
  budget : ∀ i ∈ T.roots, ∑ j ∈ T.within i, ‖T.inner i j‖^2 ≤ 1
  sites : ∀ i ∈ T.roots, occupancy (T.within i) (fun j => (T.ways i j).stop) B
  lifts : ∀ i ∈ T.roots, ∀ j ∈ T.within i, monotone (T.ways i j).path

def ListBounds (s : ActualU1ResidualStage) (T : Roster s.reference.geometry.n ι κ)
    (r : ℕ) (P : ℝ) : Prop :=
  ∀ i ∈ T.roots, PerPair s (T.key i).1 (T.within i) (T.ways i) r P

#print axioms XuGap.SeaGeometry.Roster
#print axioms XuGap.SeaGeometry.assembled
#print axioms XuGap.SeaGeometry.assembled_cont
#print axioms XuGap.SeaGeometry.Plan
#print axioms XuGap.SeaGeometry.ListBounds

end XuGap.SeaGeometry
