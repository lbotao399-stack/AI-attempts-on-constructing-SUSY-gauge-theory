import B7ActualOldComponentExplicitUsedMarginal432
import Step05ActualProductsActualWindowsUnionMarginal432

/-! The original §10.4, §10.4.2 physical Z-coordinate
transformation acts on complete color blocks. A component
registering an individual explicit Z endpoint must NOT be
assumed invariant under its within-link Ad(Vbar^-1) rotation.
Saturate its USED coordinate set by all three colors at each
actual endpoint (no additional spatial anchors); the original
nested Gaussian marginal returns the unsaturated observer when
it really ignores those extra colors. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open Matrix MeasureTheory
noncomputable section
variable {n:ℕ}[NeZero n]
variable {I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (w:Windows I (Link n×Fin 3))
variable (Sraw:Finset (Link n))(Zreads:Finset I)

def actualOldUsedColorPhysicalLinks432:Finset (Link n):=
  Sraw ∪ Zreads.image (fun i=>(w.loc i).1)

def actualOldUsedColorSaturated432:Finset I:=
  actualOldUsedCoordinates432 w (actualOldUsedColorPhysicalLinks432 w Sraw Zreads)

theorem actualOldUsedColorSaturationMem432(i:I):
    i∈actualOldUsedColorSaturated432 w Sraw Zreads↔
      (w.loc i).1∈Sraw ∨ ∃j∈Zreads,(w.loc j).1=(w.loc i).1:=by
  classical
  unfold actualOldUsedColorSaturated432 actualOldUsedColorPhysicalLinks432
  rw [actualOldUsedCoordinates_mem432]
  simp [Finset.mem_image]

theorem actualOldUsedColorSaturatedContains432:
    actualOldComponentCoordinates432 w Sraw Zreads⊆
      actualOldUsedColorSaturated432 w Sraw Zreads:=by
  intro i hi
  rw [actualOldUsedColorSaturationMem432]
  rcases Finset.mem_union.mp hi with hr|hz
  · exact Or.inl ((actualOldUsedCoordinates_mem432 w Sraw i).mp hr)
  · exact Or.inr ⟨i,hz,rfl⟩

theorem actualOldUsedColorSameLink432(i j:I)
    (h:(w.loc i).1=(w.loc j).1):
    i∈actualOldUsedColorSaturated432 w Sraw Zreads↔
      j∈actualOldUsedColorSaturated432 w Sraw Zreads:=by
  simp only [actualOldUsedColorSaturationMem432,h]

/-- Full actual spatial endpoints unchanged; each saturated
active color belongs to an originally read raw link OR actual
explicit endpoint link, never an unrelated window. -/
theorem actualOldUsedColorSpatial432(i:I)
    (h:i∈actualOldUsedColorSaturated432 w Sraw Zreads):
    (w.loc i).1∈actualOldUsedColorPhysicalLinks432 w Sraw Zreads:=
  (actualOldUsedCoordinates_mem432 w _ i).mp h

local notation "Used"=>actualOldComponentCoordinates432 w Sraw Zreads
local notation "Sat"=>actualOldUsedColorSaturated432 w Sraw Zreads

/-- Actual nested selected physical covariance and mean.
The existing union is literally the saturated roster by subset.
The selected principal inverse is obtained after marginal,
not by a principal precision submatrix. No new Gaussian law. -/
theorem actualOldUsedColorSaturatedUnion432:
    actualProductsUsedUnion432 Used Sat=Sat:=by
  exact Finset.union_eq_right.mpr
    (actualOldUsedColorSaturatedContains432 w Sraw Zreads)

/-- This is the exact return from the color-saturated actual
Used marginal to the original actual Used observer, in the
existing nested-index equivalence. No independent integration
for individual endpoint colors. -/
theorem actualOldUsedColorSaturatedMarginal432
    (A:Rows (Link n×Fin 3) RR)(hCov:(w.cov A).PosDef)
    (β:ℂ)(hb:0<β.re)(z:actualProductsUnionPartA432 Used Sat→ℝ):
    let U:=actualProductsUsedUnion432 Used Sat
    let V:=actualProductsUnionPartA432 Used Sat
    let wU:=actualUsedCoordinateWindow w U
    (∫u:{i:U//i∉V}→ℝ,
      actualComplexDensity (wU.cov A)⁻¹ β
        (Sum.elim z u∘(actualUsedUnusedEquiv V).symm))=
      actualComplexDensity
        (((actualUsedCoordinateWindow w Used).cov A).submatrix
          (actualProductsUnionPartAEquiv432 Used Sat)
          (actualProductsUnionPartAEquiv432 Used Sat))⁻¹ β z:=
  actualProductsActualWindowsUnionMarginal432 w A Used Sat hCov β hb z

end
end Step17Source.Occupied.Marked