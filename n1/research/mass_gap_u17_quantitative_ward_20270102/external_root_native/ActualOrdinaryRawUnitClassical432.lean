import ActualFirstTopCanonicalGoodReads432
import ActualOrdinaryClassicalChildRecord432
import ActualOldStationaryPhysicalCurvatureValuePrice432

/-! Fresh raw unit Scl C3/C4 source from the exact tracked
original canonical positive-face records and actual physical
based curvature. The historical module of this name is absent
from the reviewed tree. The tracked unit formulas
B7ActualOldChronologicalOneUsedClassical432 are the numerical
source. The output kept guard is the same original complete
incident top flag/no-bad query. This is source candidate,
not historical byte identity or native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}

/-- The original canonical face data is already positive,
with its signed H transform in the record coefficient.
A second orientation multiplier would be incorrect. -/
def actualFirstHardFineTopBased432
    (route:List Step)(p:ActualStationaryPlane):
    ActualStationaryBasedCurvature :=
  ⟨route,.face p.val.1 p.val.2,1⟩

/-- Exact same physical unit coefficient as the tracked
original actualOldPriorC3UnitValue432; keep the complete
numbered color sum and take the real value for Scl. -/
def actualOrdinarySclC3Record432
    (r:ActualOrdinaryClassicalC3Record N)(U:Paper.GaugeField N):ℝ :=
  (∑ c:Fin 3→Fin 3,((r.coeff*r.tint c:ℝ):ℂ)*
    ∏ j:Fin 3,actualStationaryBasedValue U r.root
      (actualFirstHardFineTopBased432 (r.route j) (r.plane j)) (c j)).re

def actualOrdinarySclC4Record432
    (r:ActualOrdinaryClassicalC4Record N)(U:Paper.GaugeField N):ℝ :=
  (∑ c:Fin 4→Fin 3,((r.coeff*r.tint c:ℝ):ℂ)*
    ∏ j:Fin 4,actualStationaryBasedValue U r.root
      (actualFirstHardFineTopBased432 (r.route j) (r.plane j)) (c j)).re

/-- Only the literal original top good mask is applied.
No β, independent loop C2, new fit, or second H average. -/
def actualOrdinarySclC3Kept432
    (r:ActualOrdinaryClassicalC3Record N)(U:Paper.GaugeField N)
    (t:ℝ)(X:Finset (Paper.Lattice N)):ℝ := by
  classical
  exact if actualTopGood432 U t X then actualOrdinarySclC3Record432 r U else 0

def actualOrdinarySclC4Kept432
    (r:ActualOrdinaryClassicalC4Record N)(U:Paper.GaugeField N)
    (t:ℝ)(X:Finset (Paper.Lattice N)):ℝ := by
  classical
  exact if actualTopGood432 U t X then actualOrdinarySclC4Record432 r U else 0

/-- The actual full numbered direct geometric read roster is
available separately from the incident flag-only queries. -/
def actualFreshSclC3BasedReads432
    (r:ActualOrdinaryClassicalC3Record N):List (ActualStationaryLink N) :=
  (List.ofFn (fun j:Fin 3=>actualStationaryBasedReads r.root
    (actualFirstHardFineTopBased432 (r.route j) (r.plane j)))).flatten

def actualFreshSclC4BasedReads432
    (r:ActualOrdinaryClassicalC4Record N):List (ActualStationaryLink N) :=
  (List.ofFn (fun j:Fin 4=>actualStationaryBasedReads r.root
    (actualFirstHardFineTopBased432 (r.route j) (r.plane j)))).flatten

theorem actualFreshSclC3BasedReadMem432
    (r:ActualOrdinaryClassicalC3Record N)(j:Fin 3)
    (e:ActualStationaryLink N)
    (h:e∈actualStationaryBasedReads r.root
      (actualFirstHardFineTopBased432 (r.route j) (r.plane j))):
    e∈actualFreshSclC3BasedReads432 r := by
  unfold actualFreshSclC3BasedReads432
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩

theorem actualFreshSclC4BasedReadMem432
    (r:ActualOrdinaryClassicalC4Record N)(j:Fin 4)
    (e:ActualStationaryLink N)
    (h:e∈actualStationaryBasedReads r.root
      (actualFirstHardFineTopBased432 (r.route j) (r.plane j))):
    e∈actualFreshSclC4BasedReads432 r := by
  unfold actualFreshSclC4BasedReads432
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩

/-- This is precisely the use made by the original
B7ActualOldOutputRawUnitSclNumericalReadAgreement432:
the equality of the full flag and all actual based
color readings gives equality of the kept record. -/
theorem actualFreshSclC3KeptReadAgreement432
    (r:ActualOrdinaryClassicalC3Record N)(U V:Paper.GaugeField N)
    (t:ℝ)(X:Finset (Paper.Lattice N))
    (hgood:actualTopGood432 U t X=actualTopGood432 V t X)
    (hloop:∀j:Fin 3,∀c:Fin 3,
      actualStationaryBasedValue U r.root
        (actualFirstHardFineTopBased432 (r.route j) (r.plane j)) c=
      actualStationaryBasedValue V r.root
        (actualFirstHardFineTopBased432 (r.route j) (r.plane j)) c):
    actualOrdinarySclC3Kept432 r U t X=
      actualOrdinarySclC3Kept432 r V t X := by
  classical
  simp [actualOrdinarySclC3Kept432,actualOrdinarySclC3Record432,hgood,hloop]

theorem actualFreshSclC4KeptReadAgreement432
    (r:ActualOrdinaryClassicalC4Record N)(U V:Paper.GaugeField N)
    (t:ℝ)(X:Finset (Paper.Lattice N))
    (hgood:actualTopGood432 U t X=actualTopGood432 V t X)
    (hloop:∀j:Fin 4,∀c:Fin 3,
      actualStationaryBasedValue U r.root
        (actualFirstHardFineTopBased432 (r.route j) (r.plane j)) c=
      actualStationaryBasedValue V r.root
        (actualFirstHardFineTopBased432 (r.route j) (r.plane j)) c):
    actualOrdinarySclC4Kept432 r U t X=
      actualOrdinarySclC4Kept432 r V t X := by
  classical
  simp [actualOrdinarySclC4Kept432,actualOrdinarySclC4Record432,hgood,hloop]

end
end Step17Source.Occupied.Marked
