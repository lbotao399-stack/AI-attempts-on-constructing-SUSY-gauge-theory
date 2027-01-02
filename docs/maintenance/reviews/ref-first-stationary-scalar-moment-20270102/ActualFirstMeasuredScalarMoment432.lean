import ActualFirstStationaryMeasuredLiftCoefficient432

/-! Direct finite measured scalar ordinary moment, with complete
centered physical argument digits and ordered axial-hit positions.
The actual original fixed scalar key/shape alias must still be
bound. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open Step17Source.Occupied.Marked.StationaryHav
open XuGap.ActualStationarySignedAxialIncidence432
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {M:ℕ+}
abbrev ScalarArgDigits (M:ℕ+) := Fin 2→((Fin 4→Fin M.val)×Fin 4)
def scalarActualArgs (lower:ℤ)(d:ScalarArgDigits M):Fin 2→FirstStationaryLiftArgument432 :=
  fun q=>(fun μ=>lower+((d q).1 μ).val,(d q).2)

def scalarActualHits (lower:ℤ)(d:ScalarArgDigits M)(q:Fin 2):List FirstStationaryBasedHit432 :=
  firstStationaryAxisHits432 (scalarActualArgs lower d q).1
    (scalarActualArgs lower d q).2 M.val lower

abbrev ScalarActualPositions (lower:ℤ)(d:ScalarArgDigits M):=
  ∀q:Fin 2,Fin (scalarActualHits lower d q).length

def scalarActualHit (lower:ℤ)(d:ScalarArgDigits M)
    (p:ScalarActualPositions lower d)(q:Fin 2):FirstStationaryBasedHit432 :=
  (scalarActualHits lower d q).get (p q)

/-- One chosen positive orientation per plane. The axial hits
already satisfy μ<ν. Retain a sign if an input adapter presents
the opposite orientation; winding is NOT an ordinary plane. -/
def scalarOrdinaryPlaneSigned (h:FirstStationaryBasedHit432)(μ ν:Fin 4):ℝ :=
  match h.kind with
  | .face i j => if i=μ∧j=ν then h.sign else if i=ν∧j=μ then -h.sign else 0
  | .winding _ => 0

/-- Original R coefficient already includes negative 1/2 ordered
mixed derivative. Project scalar reality and color once, without
another factor 1/2 in the ordered pair-array convention. -/
def scalarActualColorCoeff
    (R:Paper.Lattice M→(Fin 2→FirstStationaryLiftArgument432)→ColorTensor 2)
    (root:Paper.Lattice M)(lower:ℤ)(d:ScalarArgDigits M)(c:Fin 2→Fin 3):ℝ :=
  (firstColorProject2 (R root (scalarActualArgs lower d)) c).re

def scalarActualPairValue
    (R:Paper.Lattice M→(Fin 2→FirstStationaryLiftArgument432)→ColorTensor 2)
    (U:Paper.GaugeField M)(root:Paper.Lattice M)(lower:ℤ)(d:ScalarArgDigits M)
    (p:ScalarActualPositions lower d):ℂ :=
  ∑c:Fin 2→Fin 3,(scalarActualColorCoeff R root lower d c:ℂ) *
    ∏q:Fin 2,firstStationaryBasedPaper432 M U root
      (scalarActualHit lower d p q) (c q)

def scalarActualMomentTrace
    (R:Paper.Lattice M→(Fin 2→FirstStationaryLiftArgument432)→ColorTensor 2)
    (root:Paper.Lattice M)(lower:ℤ):ℝ :=
  ∑d:ScalarArgDigits M,∑p:ScalarActualPositions lower d,
    (∑c:Fin 3,scalarActualColorCoeff R root lower d (fun _=>c)) *
    ∑μ:Fin 4,∑ν:Fin 4,if μ<ν then
      scalarOrdinaryPlaneSigned (scalarActualHit lower d p 0) μ ν *
      scalarOrdinaryPlaneSigned (scalarActualHit lower d p 1) μ ν else 0

/-- Trace of the complete ordinary six-plane by three-color
moment, averaged over all output roots. Signed H average
fixes this trace, so its resulting common diagonal is m.
Winding slots remain in the functional, but never in this trace.
No finite keep is allowed to move this fitted coefficient. -/
def scalarActualMeasuredUf
    (R:Paper.Lattice M→(Fin 2→FirstStationaryLiftArgument432)→ColorTensor 2)
    (lower:ℤ):ℝ :=
  (2:ℝ)/(18*(Fintype.card (Paper.Lattice M):ℝ)) *
    ∑root:Paper.Lattice M,scalarActualMomentTrace R root lower

/-- True scalar source geometry before finite keep. Original
root is a centered physical site; cut is the author cut,
not the already-centered cut. -/
abbrev ScalarDirectRootKey (M:ℕ+)(lower:ℤ) :=
  Σ root:Paper.Lattice M,Σ d:ScalarArgDigits M,ScalarActualPositions lower d

abbrev ScalarDirectHKey (M:ℕ+)(lower:ℤ) :=
  Paper.Lattice M × SignedChannel × ScalarDirectRootKey M lower

def scalarDirectAuthorAnchor (cut:Paper.Lattice M)(lower:ℤ)
    (p:ScalarDirectHKey M lower):Slot M :=
  slotEquiv M (physicalSpatial p.2.1 p.1 p.2.2.1+
    actualCenteredCoarseShift M cut,0,0)

def scalarDirectFullReads {Read:Type}
    (r:(Paper.Lattice M×Fin 4)→List Read)(lower:ℤ)(p:ScalarDirectHKey M lower):List Read :=
  ((List.ofFn fun q:Fin 2=>actualOccupiedPaperReadList p.2.2.1
    (firstStationaryBasedLoop432 M.val
      (scalarActualHit lower p.2.2.2.1 p.2.2.2.2 q))).flatten)
      .flatMap (r∘physicalPositiveRead p.2.1 p.1)

def scalarDirectAveragedFiniteBank
    (R:Paper.Lattice M→(Fin 2→FirstStationaryLiftArgument432)→ColorTensor 2)
    (U:Paper.GaugeField M)(cut:Paper.Lattice M)(stride:ℕ)(a:ℝ)(lower:ℤ)
    (keep:Finset (ScalarDirectHKey M lower)):
    OriginalActualCompletePathMatrix948.PathMatrix (Slot M) (Slot M) where
  Path i j:={p:keep // i=j∧scalarDirectAuthorAnchor cut lower p.val=i}
  finite i j:=by classical infer_instance
  coef _ _ p:=
    let e:=p.val.val
    (1/((Fintype.card (Paper.Lattice M):ℂ)*(Fintype.card SignedChannel:ℂ))) *
    scalarActualPairValue R (physicalPullback e.2.1 e.1 U)
      e.2.2.1 lower e.2.2.2.1 e.2.2.2.2
  weight _ _ p:=
    let e:=p.val.val
    Real.exp (a*stride*∑q:Fin 2,(firstStationaryBasedLoop432 M.val
      (scalarActualHit lower e.2.2.2.1 e.2.2.2.2 q)).length)
  weight_nonneg _ _ _:=le_of_lt (Real.exp_pos _)

variable {N:ℕ+}{Read:Type}
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
  (tree:ActualStationaryPaperTree (N*2))(η K a:ℝ)
  (readX:(Paper.Lattice N×Fin 4)→List Read)
  (readC:(Paper.Lattice M×Fin 4)→List Read)(lo hi:ℝ)

def actualFirstDirectMeasuredUf432(lower:ℤ):ℝ :=
  scalarActualMeasuredUf
    (actualFirstMeasuredLiftR2_432 step hNM cutN cutOut tree η K a readX readC lo hi)
    lower

def actualFirstDirectMeasuredRout432(lower:ℤ)(Wstar:Paper.GaugeField M)
    (keep:Finset (ScalarDirectHKey M lower)):
    OriginalActualCompletePathMatrix948.PathMatrix (Slot M) (Slot M) :=
  scalarDirectAveragedFiniteBank
    (actualFirstMeasuredLiftR2_432 step hNM cutN cutOut tree η K a readX readC lo hi)
    (actualCenteredCoarseField M cutOut Wstar) cutOut step.L a lower keep

end Step17Source.Occupied.Marked.OlderReferenceFirst
