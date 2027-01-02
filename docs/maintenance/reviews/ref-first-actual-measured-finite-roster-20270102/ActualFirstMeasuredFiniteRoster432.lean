import ActualFirstStationaryMeasuredEmission432
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

/-! Explicit finite encoding of the actual original row-root degree
one/two measured Gout keys (centered physical argument, actual shortest
endpoint lift and every ordered axial hit). Source candidate; no native
elaboration or claim of identity with the missing historical decoder. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualStationarySignedAxialIncidence432
open scoped BigOperators
variable {M:ℕ+}

def measuredEndpointLift432 (d:Fin 4→Fin (2*M.val+1)):LiftVector:=
  fun μ=>(d μ).val-(M.val:ℤ)

def measuredArgument432 (lower:ℤ)(p:(Fin 4→Fin M.val)×Fin 4):FirstStationaryLiftArgument432:=
  (fun μ=>lower+(p.1 μ).val,p.2)

abbrev MeasuredRawCode432 (k:ℕ)(lower:ℤ):Type:=
  Σ d:Fin 4→Fin (2*M.val+1),
    Σ arg:Fin k→(Fin 4→Fin M.val)×Fin 4,
      ∀q:Fin k,Fin (firstStationaryAxisHits432
        (measuredArgument432 (M:=M) lower (arg q)).1
        (measuredArgument432 (M:=M) lower (arg q)).2 M.val lower).length

def MeasuredDegreeCode432 (k:ℕ)(i j:SpinSite M)(lower:ℤ):Type:=
  {p:MeasuredRawCode432 (M:=M) k lower //
     actualOccupiedPaperRouteEnd i.1 (canonicalRoute (measuredEndpointLift432 p.1))=j.1 ∧
     ∀μ:Fin 4,2*((measuredEndpointLift432 p.1) μ).natAbs≤M.val}

instance (k:ℕ)(i j:SpinSite M)(lower:ℤ):
    Fintype (MeasuredDegreeCode432 k i j lower):=by
  classical
  unfold MeasuredDegreeCode432 MeasuredRawCode432
  infer_instance

def measuredDecode432 {k:ℕ}{i j:SpinSite M}{lower:ℤ}
    (p:MeasuredDegreeCode432 k i j lower):ActualFirstMeasuredDegreeKey432 k i j lower where
  displacement:=measuredEndpointLift432 p.val.1
  endpoint:=p.property.1
  shortest:=p.property.2
  decoded:=
    {arg:=fun q=>measuredArgument432 lower (p.val.2.1 q)
     selectHit:=p.val.2.2}
  centered q μ:=by
    dsimp [measuredArgument432]
    have h:((p.val.2.1 q).1 μ).val<M.val:=((p.val.2.1 q).1 μ).isLt
    omega

/-- Exact enumeration of every literal key. Finset.image does NOT
collapse repeated physical hits: the proof target here is equality of
full decoded records, including the hit number, not of physical reads.
The intended completeness proof is the bounded-coordinate inverse
described in README; it remains an unelaborated source obligation. -/
def actualFirstMeasuredDegreeAll432(k:ℕ)(i j:SpinSite M)(lower:ℤ):
    Finset (ActualFirstMeasuredDegreeKey432 k i j lower):=by
  classical
  exact Finset.univ.image measuredDecode432

def actualFirstMeasuredDegreeKeep432(k:ℕ)(i j:SpinSite M)(lower:ℤ)(K:ℕ):
    Finset (ActualFirstMeasuredDegreeKey432 k i j lower):=by
  classical
  exact (actualFirstMeasuredDegreeAll432 k i j lower).filter
    (fun p=>actualFirstMeasuredDegreeLength432 p≤K)

end Step17Source.Occupied.Marked.OlderReferenceFirst
