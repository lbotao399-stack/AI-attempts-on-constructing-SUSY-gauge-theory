import SectorGap.CurrentPanel
import SectorGap.MeanWords
import SectorGap.CutoffProbe

/-! # One finite renormalization and one calibrated column per test -/

noncomputable section
local instance (priority := 2000) measureCurrentBox : MeasurableSpace GoT.E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
open MeasureTheory GoT LatticeGap LatticeDag BoundsSplit Symmetry
open ChargeCalibration LatticeSymm
namespace SectorGap.FiniteCell

structure Plateau where
  h : GoT.Test
  g : GoT.Test
  compact : HasCompactSupport g
  unit : (∫ x, g x) = 1
  around : Energy.Plateau h g

variable {tr : Trajectory} (R : Renormalization tr) (u : Plateau)

def box (m : ℕ) (s t : ℂ) : FluxTest.Box tr where
  D := ⟨Ordered.atZero R,Ordered.meanO (Ordered.atZero R),OneMap.homogeneous,
    fun μ => lrefl (μ-1),1 / (32 * 3 ^ m)⟩
  U := current s t
  Ub := adjoint (current s t)
  h := u.h
  g := u.g
  compact := u.compact
  unit := u.unit
  around := u.around

theorem names_on_box {P : Programme} (X : LatticeGap.Xi.Auxiliary P)
    (n : FieldNodes.Names) (m : ℕ) (s t : ℂ) (V : Label) :
    let Y := box X.R0 u m s t
    let J := SiteMean.chosen n V s t
    Y.D = (SiteMean.ordered X).notes (SiteMean.base X m) ∧ Y.U = J.J ∧ Y.Ub = J.Jb :=
  ⟨rfl,rfl,rfl⟩

theorem allowed (m : ℕ) (s t : ℂ) (μ : Fin 4) (α : Fin 2) :
    (box R u m s t).U μ α ∈ (box R u m s t).D.G := by
  let n : FieldNodes.Names := ⟨0,0,0,current s t,0,0,0,0⟩
  exact Or.inr (odd_current (n := n) (current_law rfl) μ α)

/-- Geometry alone suffices to assemble a panel for this column. -/
def tests (m : ℕ) (s t : ℂ) {i : ℕ} (f : Fin 3 → GoT.Test)
    (d : ℝ) (hd : 0 < d)
    (inside : ∀ j, ∀ x ∈ tsupport (f j), ∀ μ, |x μ| ≤ tr.side i / 2 - d)
    (forward : ∀ j, ∀ x ∈ tsupport (f j), d ≤ x 0) :
    Three (box R u m s t) i :=
  ⟨f,d,hd,allowed R u m s t 0,inside,forward⟩

theorem one_component (m : ℕ) (s t : ℂ) (p : Frame) (w : Direction) :
    (box R u m s t).U 0 0 - (∑ j, column p w j • basis j 0 0) ∈ freeNull ↔
      s = column p w 0 ∧ t = column p w 1 :=
  one_read (X := box R u m s t) (s := s) (t := t) rfl 0 0

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.names_on_box
#print axioms SectorGap.FiniteCell.allowed
#print axioms SectorGap.FiniteCell.one_component
