import ActualStationaryC3C4CoupledLaurentTensor432
import Step05ActualFirstRawTopGeometricColorTensorRoster432

/-! Literal actual independent/dependent-last null contraction
source shift tickets on integer lifted coordinates, before common
hull reentry. A shifted dependent term moves the whole physical
origin by minus its unit axis, not merely its final plaquette. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

abbrev RawTopNullSlot432(k:ℕ):Type:=Option(Fin k)

def rawTopNullPhysicalSlot432(k:ℕ):RawTopNullSlot432 k→Fin(k+1)
  | some g=>Fin.castSucc g
  | none=>Fin.last k

structure ActualRawTopNullShiftTicket432(k:ℕ) where
  slot:RawTopNullSlot432 k
  z:ActualStationaryLaurentExponent432 k
  types:Fin(k+1)→Finset(Fin 4)
  axis:Fin 4
  axisMem:axis∈types (rawTopNullPhysicalSlot432 k slot)
  three:(types (rawTopNullPhysicalSlot432 k slot)).card=3
  shifted:Bool

def ActualRawTopNullShiftTicket432.outputTypes {k:ℕ}
    (a:ActualRawTopNullShiftTicket432 k):Fin(k+1)→Finset(Fin 4):=
  Function.update a.types (rawTopNullPhysicalSlot432 k a.slot)
    ((a.types (rawTopNullPhysicalSlot432 k a.slot)).erase a.axis)

def ActualRawTopNullShiftTicket432.sign {k:ℕ}
    (a:ActualRawTopNullShiftTicket432 k):ℝ:=
  (-1:ℝ)^(((a.outputTypes (rawTopNullPhysicalSlot432 k a.slot)).filter
    (fun i=>i<a.axis)).card)*(if a.shifted then 1 else -1)

def ActualRawTopNullShiftTicket432.outputExponent {k:ℕ}
    (a:ActualRawTopNullShiftTicket432 k):ActualStationaryLaurentExponent432 k:=
  fun r=>a.z r+(if a.shifted ∧ r.2=a.axis then
    match a.slot with
    | some g=>if r.1=g then 1 else 0
    | none=>-1
    else 0)

def ActualRawTopNullShiftTicket432.originShift {k:ℕ}
    (a:ActualRawTopNullShiftTicket432 k):LiftVector:=
  fun μ=>if a.shifted ∧ a.slot=none ∧ μ=a.axis then -1 else 0

def ActualRawTopNullShiftTicket432.oldAnchorPosition {k:ℕ}
    (a:ActualRawTopNullShiftTicket432 k)(j:Fin(k+1)):LiftVector:=
  Fin.lastCases 0 (fun i μ=>a.outputExponent (i,μ)) j

/-- Position relative to the true shared unshifted anchor
after the dependent branch moves its whole old origin. -/
def ActualRawTopNullShiftTicket432.commonAnchorPosition {k:ℕ}
    (a:ActualRawTopNullShiftTicket432 k)(j:Fin(k+1)):LiftVector:=
  fun μ=>a.oldAnchorPosition j μ-a.originShift μ

theorem rawTopNullIndependentPosition432 {k:ℕ}
    (a:ActualRawTopNullShiftTicket432 k)(g:Fin k)(hg:a.slot=some g)
    (i:Fin k)(μ:Fin 4):
    a.commonAnchorPosition (Fin.castSucc i) μ=
      a.z (i,μ)+(if a.shifted ∧ i=g ∧ μ=a.axis then 1 else 0):=by
  classical
  simp [ActualRawTopNullShiftTicket432.commonAnchorPosition,
    ActualRawTopNullShiftTicket432.oldAnchorPosition,ActualRawTopNullShiftTicket432.outputExponent,
    ActualRawTopNullShiftTicket432.originShift,hg]
  split <;> simp_all

theorem rawTopNullDependentOtherPosition432 {k:ℕ}
    (a:ActualRawTopNullShiftTicket432 k)(hg:a.slot=none)(i:Fin k)(μ:Fin 4):
    a.commonAnchorPosition (Fin.castSucc i) μ=a.z (i,μ):=by
  classical
  simp [ActualRawTopNullShiftTicket432.commonAnchorPosition,
    ActualRawTopNullShiftTicket432.oldAnchorPosition,ActualRawTopNullShiftTicket432.outputExponent,
    ActualRawTopNullShiftTicket432.originShift,hg]
  split <;> simp_all

theorem rawTopNullDependentLastPosition432 {k:ℕ}
    (a:ActualRawTopNullShiftTicket432 k)(hg:a.slot=none)(μ:Fin 4):
    a.commonAnchorPosition (Fin.last k) μ=if a.shifted ∧ μ=a.axis then 1 else 0:=by
  classical
  simp [ActualRawTopNullShiftTicket432.commonAnchorPosition,
    ActualRawTopNullShiftTicket432.oldAnchorPosition,ActualRawTopNullShiftTicket432.originShift,hg]
  split <;> simp_all

end Step17Source.Occupied.Marked
