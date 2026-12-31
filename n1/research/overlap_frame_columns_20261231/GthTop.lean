import AftRot

/-!
# Test only restrictions of top coefficient functionals
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel
variable {T : Theory} {N : ℕ} {F : Frame freeM T}

def restrictDual (T : Theory) (N : ℕ) :
    Module.Dual ℂ T.L →ₗ[ℂ] Module.Dual ℂ (T.dim (N+1)) where
  toFun l := l.comp (T.dim (N+1)).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def topForms (T : Theory) (N : ℕ) : Submodule ℂ (Module.Dual ℂ (T.dim (N+1))) :=
  (T.dim N).dualAnnihilator.map (restrictDual T N)

def onFields (F : Frame freeM T) (N : ℕ) :=
  (basis (freeM.X N)).map (F.J N 0).symm

def onTop (F : Frame freeM T) (N : ℕ) :
    Basis (Fin (finrank ℂ (topForms T N))) ℂ (topForms T N) := by
  letI : FiniteDimensional ℂ (T.dim (N+1)) := Module.Finite.equiv (F.J (N+1) 0).symm
  exact Module.finBasis ℂ (topForms T N)

def rateUp (F : Frame freeM T) (N i : ℕ) : ℝ := F.r i ^ ((N : ℝ) / 2 - 4 + 2 / 100)

def rateDown (F : Frame freeM T) (N i : ℕ) : ℝ := F.r i ^ (4 - ((N : ℝ) + 1) / 2 + 2 / 100)

def topEntry (F : Frame freeM T) (N : ℕ) (x : freeM.X (N+1)) (i : ℕ) :
    topForms T N →ₗ[ℂ] ℂ where
  toFun l := l.val ((F.J (N+1) i).symm x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Growth (F : Frame freeM T) : Prop where
  r_pos : ∀ i, 1 ≤ F.r i
  top : Tendsto F.r atTop atTop
  up : ∀ N j, ∃ C : ℝ, ∀ i, ‖F.J N i (onFields F N j)‖ ≤ C * rateUp F N i
  down : ∀ N k j, ∃ C : ℝ, ∀ i,
    ‖topEntry F N (basis (freeM.X (N+1)) j) i (onTop F N k)‖ ≤ C * rateDown F N i

#print axioms FrameRotation.restrictDual
#print axioms FrameRotation.topForms
#print axioms FrameRotation.onFields
#print axioms FrameRotation.onTop
#print axioms FrameRotation.rateUp
#print axioms FrameRotation.rateDown
#print axioms FrameRotation.topEntry
#print axioms FrameRotation.Growth
end FrameRotation
