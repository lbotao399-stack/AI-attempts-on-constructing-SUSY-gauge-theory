import LevelFlow.Degree
import LevelFlow.Reference

/-! Compute the matrices in Short distance (8) with the mass-zero projected Wick seed. The transfer can depend on the input weight. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
namespace LevelFlow

open ColumnTwist MeasureTheory

variable {d : ℕ}

structure Start (d : ℕ) where
  level : Layer Field d
  Ω : Type
  [meas : MeasurableSpace Ω]
  Q : Type
  [finite : Fintype Q]
  [eqQ : DecidableEq Q]
  law : Measure Ω
  stencil : Ω → Stencil Q
  lift : Label →ₗ[ℂ] Raw
  transfer : ℕ → Raw →ₗ[ℂ] Responses level.X

attribute [instance] Start.meas Start.finite Start.eqQ

variable (A : Start d)

def Start.regular : Prop :=
  A.level.aligned quarter ∧ WeightTurn.Lift A.lift ∧
  ∀ m, 0 < m → m ≤ d → ∀ x, A.transfer m (rawQuarter x) = A.level.tests.act (A.transfer m x)

def Start.seed (n : ℕ) : Label →ₗ[ℂ] Responses A.level.X :=
  start A.law A.stencil (A.transfer n) A.lift

def Start.e (n : ℕ) : Label →ₗ[ℂ] Inputs Field true n :=
  (fit A.level.tests.read A.level.columns true n).comp (A.seed n)

def Start.matches (n : ℕ) (v : Label) (y : Inputs Field true n) : Prop :=
  readings A.level.tests.read true n (spanMap A.level.columns true n y) =
    readings A.level.tests.read true n (A.seed n v)

theorem Start.unique (h : A.regular) {n : ℕ} (k : n ≤ d) (v : Label) (y : Inputs Field true n) :
    A.matches n v y ↔ y = A.e n v :=
  (A.level.tests.all_on A.level.pivots h.1.2 (k.trans A.level.fits) true).1.unique

theorem Start.solve (h : A.regular) {n : ℕ} (k : n ≤ d) (v : Label) :
    A.matches n v (A.e n v) := (A.unique h k v _).mpr rfl

theorem Start.e_turn (h : A.regular) {n : ℕ} (p : 0 < n) (k : n ≤ d) (v : Label) :
    asRows n (A.e n (lQuarter v)) = action quarter Unit n (asRows n (A.e n v)) := by
  have e := A.level.tests.eight A.law A.stencil (A.transfer n)
    A.level.pivots h.1.2 (k.trans A.level.fits) h.2.1 (h.2.2 n p k) (A.e n)
    (A.solve h k) v
  rw [e,← h.1.1]
  rfl

end LevelFlow

#print axioms LevelFlow.Start.unique
#print axioms LevelFlow.Start.solve
#print axioms LevelFlow.Start.e_turn
