import Regularity.Projection

/-!
# The maximal weak Dirac graph and its action on smooth sections
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory

open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
open XuGap.NativePTransitions947 (Vec)
open XuGap.NativeGridCells947 (unitMeasure)
open Submodule
variable {s : Selection} {X Y U V : CellSpace} {u v : Vec → Fiber}


def distribution (s : Selection) (X Y : CellSpace) : Prop :=
  ∀ v, ∀ p : Test v, ⟪X,cellOf (p.dirac s.ε)⟫_ℂ + ⟪Y,cellOf p⟫_ℂ = 0

theorem cell_inner (p : Test u) (q : Test v) :
    ⟪cellOf p,cellOf q⟫_ℂ = ∫ x, pairing u v x ∂unitMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cell_eq p,cell_eq q] with x a b
  rw [a,b]
  rfl

theorem distribution_of_test (s : Selection) (p : Test u) :
    distribution s (cellOf p) (cellOf (p.dirac s.ε)) := by
  intro v q
  rw [cell_inner,cell_inner]
  exact p.green q _

theorem distribution_zero :
    distribution s X 0 ↔ X ∈ continuumSpace s := by
  rw [projection_weak]
  constructor
  · intro h v p
    simpa only [inner_zero_left,add_zero] using h v p
  intro h v p
  rw [inner_zero_left,add_zero]
  exact h v p

theorem core_representative (h : X ∈ continuumSpace s) : ∃ v, ∃ p : Test v, cellOf p = X := by
  obtain ⟨v,⟨p,_,z⟩,_⟩ := (projection_regular s X).mp h
  exact ⟨v,p,Lp.ext ((cell_eq p).trans z)⟩

theorem core_detects (s : Selection) (X : CellSpace)
    (h : ∀ v, ∀ p : Test v, ⟪X,cellOf p⟫_ℂ = 0) : X = 0 := by
  have t : X ∈ continuumSpace s := by
    rw [projection_weak]
    exact fun _ p => h _ (p.dirac s.ε)
  obtain ⟨v,p,e⟩ := core_representative t
  exact inner_self_eq_zero.mp (e ▸ h v p)

theorem distribution.single (a : distribution s X Y) (b : distribution s X V) :
    Y = V := by
  apply sub_eq_zero.mp
  apply core_detects s
  intro v p
  rw [inner_sub_left,sub_eq_zero]
  exact add_left_cancel ((a v p).trans (b v p).symm)

theorem dense_iff (s : Selection) (X : CellSpace) :
    (∀ v, ∀ p : Test v, ⟪X,cellOf p⟫_ℂ = 0) ↔ X = 0 :=
  ⟨core_detects s X,fun e _ _ => e.symm ▸ inner_zero_left _⟩

#print axioms XuGap.MagneticGrid.Regularity.distribution
#print axioms XuGap.MagneticGrid.Regularity.cell_inner
#print axioms XuGap.MagneticGrid.Regularity.distribution_of_test
#print axioms XuGap.MagneticGrid.Regularity.distribution_zero
#print axioms XuGap.MagneticGrid.Regularity.core_representative
#print axioms XuGap.MagneticGrid.Regularity.core_detects
#print axioms XuGap.MagneticGrid.Regularity.distribution.single
#print axioms XuGap.MagneticGrid.Regularity.dense_iff

end XuGap.MagneticGrid.Regularity
