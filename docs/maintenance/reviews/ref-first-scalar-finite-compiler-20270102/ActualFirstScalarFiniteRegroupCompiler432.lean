import ActualFirstScalarRegroupKey432
import ActualFirstNativeScalarReanchor432
import ActualOldNativeAffineSignedFaceEquiv432
import ActualFirstHeldPostGraphLogBorel432

/-! Finite exact matched generator bank. Only actual raw structural
keep and actual J keep are used; no selection on coefficient or
raw retained Boolean. One exact original J residual remains per
kept key. Native candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.StationaryHav Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.VariableHistory Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open XuGap.ActualRepairReferenceCell851 XuGap.ActualPhysicalRowsBuild851
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩

/-- Positive plane decoder for the literal native HistTwo keys. -/
def firstFinitePlane (p:HistTwo):FirstDirectPlane :=
  ⟨(orderedFaceAxis p 0,orderedFaceAxis p 1),by
    have hne:=actualOldNativeOrderedFaceAxesNe432 p
    apply lt_of_le_of_ne _ hne
    unfold orderedFaceAxis
    simp only [if_pos rfl,show (1:Fin 2)≠0 by decide,if_false]
    exact Finset.min'_le_max' _ _⟩

def firstFiniteRawIsTwoArm : ActualOldOutputSclKey432 M→Bool
  | .inl _=>true
  | .inr _=>false

/-- Redundant translation t is a label, not a new independent
physical source. C3/C4 are retained unsplit. -/
def firstFiniteRawTranslations (k:ActualOldOutputSclKey432 M):Finset (Paper.Lattice M):=
  if firstFiniteRawIsTwoArm k then Finset.univ else {0}

abbrev FirstFiniteRawCopy (keep:Finset (ActualOldOutputSclKey432 M)):=
  Σ k:keep,{t:Paper.Lattice M//t∈firstFiniteRawTranslations k.val}

def firstFiniteRawCopyFactor {keep:Finset (ActualOldOutputSclKey432 M)}
    (r:FirstFiniteRawCopy keep):ℂ:=
  if firstFiniteRawIsTwoArm r.1.val then
    1/(Fintype.card (Paper.Lattice M):ℂ) else 1

/-- Literal inverse raw-to-Jcl key, using actual u/v lifts and
the original positive plane. Every raw direct/ell copy matches
at most one actual J label. -/
def firstFiniteRawMatch (t:Paper.Lattice M):
    ActualOldOutputSclKey432 M→Option (FirstDirectUnitHKey M)
  | .inl (.inl (h,p))=>
      let o:=firstRegroupJclPreAnchor t h (toNativeSite p.1) (0:LiftVector)
      some (t,h,o,⟨0,firstFinitePlane p.2,firstFinitePlane p.2⟩)
  | .inl (.inr (h,p,u,v))=>
      let o:=firstRegroupJclPreAnchor t h (toNativeSite p.1) u.1
      some (t,h,o,⟨fun i=>v.1 i-u.1 i,firstFinitePlane u.2,firstFinitePlane v.2⟩)
  | .inr _=>none

variable (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (Ustar:Paper.GaugeField M)(cut:Paper.Lattice M)
local notation "ellF"=>restrictActualRealMomentum (actualEllSymbol
  (actualDiagonalHistory [step]) row.σout row.cdout row.outRoot)

/-- Exactly the original contribution to the J Fourier coefficient,
not the raw retained/clip value. Does not use the raw selector. -/
def firstFiniteRawJclCoeff : ActualOldOutputSclKey432 M→ℝ
  | .inl (.inl _) => row.cdout/2
  | .inl (.inr (_,p,u,v))=>
      (actualPhysicalFourierCoefficient ellF u.1 p.2 u.2)*
        (actualPhysicalFourierCoefficient ellF v.1 p.2 v.2)/2
  | .inr _=>0

def firstFiniteJclGeometry (j:FirstDirectUnitHKey M):ℂ :=
  let W:=physicalPullback j.2.1 j.1 (actualCenteredCoarseField M cut Ustar)
  let o:=j.2.2.1
  let k:=j.2.2.2
  ∑ c:Fin 3,firstStationaryBasedPaper432 M W o (firstDirectUnitLeft k) c *
    firstStationaryBasedPaper432 M W o (firstDirectUnitRight k) c

def firstFiniteMatchedB (t:Paper.Lattice M)(k:ActualOldOutputSclKey432 M)
    (j:FirstDirectUnitHKey M):ℂ :=
  (1/((Fintype.card (Paper.Lattice M):ℂ)*(Fintype.card SignedChannel:ℂ))) *
    (firstFiniteRawJclCoeff step row k:ℂ)*firstFiniteJclGeometry Ustar cut j

/-- Literal original unit H Fourier coefficient and same repaired
geometry, one half and original H/translation weight. -/
def firstFiniteActualJValue (j:FirstDirectUnitHKey M):ℂ :=
  (1/((Fintype.card (Paper.Lattice M):ℂ)*(Fintype.card SignedChannel:ℂ))) *
    (firstDirectUnitCoeff step row.σout j.2.2.2.shift
      j.2.2.2.first j.2.2.2.second:ℂ)*firstFiniteJclGeometry Ustar cut j

variable (rawKeep:Finset (ActualOldOutputSclKey432 M))(Jkeep:Finset (FirstDirectUnitHKey M))
local notation "RC"=>FirstFiniteRawCopy rawKeep

/-- Exact structural intersection, never numeric keep. -/
def firstFiniteKeptMatch (r:RC):Option Jkeep:=by
  classical
  exact (firstFiniteRawMatch r.2.val r.1.val).bind fun j=>
    if h:j∈Jkeep then some ⟨j,h⟩ else none

def firstFiniteMatchValue (r:RC):ℂ:=
  match firstFiniteKeptMatch rawKeep Jkeep r with
  | none=>0
  | some j=>firstFiniteMatchedB step row Ustar cut r.2.val r.1.val j.val

abbrev FirstFiniteRegroupKey := RC⊕Jkeep

variable (rawValue:ActualOldOutputSclKey432 M→ℂ)
variable (rawRoot:ActualOldOutputSclKey432 M→Slot M)
variable (rawWeight:ActualOldOutputSclKey432 M→ℝ)
variable (jValue:FirstDirectUnitHKey M→ℂ)(jWeight:FirstDirectUnitHKey M→ℝ)

/-- Exact one residual per original Jcl label. Finite matching
does not implicitly prove small omitted-length tail. -/
def firstFiniteJResidual (j:Jkeep):ℂ:=by
  classical
  exact jValue j.val-∑r:RC,
    if firstFiniteKeptMatch rawKeep Jkeep r=some j then
      firstFiniteMatchValue step row Ustar cut rawKeep Jkeep r else 0

def firstFiniteRegroupValue (uf:ℂ):FirstFiniteRegroupKey rawKeep Jkeep→ℂ
  | .inl r=>uf*(firstFiniteRawCopyFactor r*rawValue r.1.val-
      firstFiniteMatchValue step row Ustar cut rawKeep Jkeep r)
  | .inr j=> -uf*firstFiniteJResidual step row Ustar cut rawKeep Jkeep jValue j

def firstFiniteRegroupAnchor:FirstFiniteRegroupKey rawKeep Jkeep→Slot M
  | .inl r=>rawRoot r.1.val
  | .inr j=>firstDirectUnitAuthorAnchor cut j.val

def firstFiniteRegroupWeight (k:FirstFiniteRegroupKey rawKeep Jkeep):ℝ:=
  match k with
  | .inl r=>rawWeight r.1.val*(match firstFiniteKeptMatch rawKeep Jkeep r with
      | none=>1
      | some j=>jWeight j.val)
  | .inr j=>jWeight j.val

def firstFiniteRegroupReads {Read:Type}
    (rawRead:ActualOldOutputSclKey432 M→List Read)(jRead:FirstDirectUnitHKey M→List Read):
    FirstFiniteRegroupKey rawKeep Jkeep→List Read
  | .inl r=>rawRead r.1.val++(match firstFiniteKeptMatch rawKeep Jkeep r with
      | none=>[]
      | some j=>jRead j.val)
  | .inr j=>jRead j.val

def firstFiniteRegroupPath (uf:ℂ)
    (hR:∀k,0≤rawWeight k)(hJ:∀k,0≤jWeight k):PathMatrix (Slot M) (Slot M) where
  Path i j:={k:FirstFiniteRegroupKey rawKeep Jkeep//
    i=j∧firstFiniteRegroupAnchor cut rawKeep Jkeep rawRoot k=i}
  finite i j:=by classical infer_instance
  coef _ _ k:=firstFiniteRegroupValue step row Ustar cut rawKeep Jkeep rawValue jValue uf k.val
  weight _ _ k:=firstFiniteRegroupWeight rawKeep Jkeep rawWeight jWeight k.val
  weight_nonneg _ _ k:=by
    rcases k.val with r|j
    · unfold firstFiniteRegroupWeight
      apply mul_nonneg (hR _)
      split
      · norm_num
      · exact hJ _
    · exact hJ _

/-- Constant in current Used. The actual caller supplies original
R and physical relative Log separately; this replaces only the
central uf(Scl-Jcl) generator. Re-run the exact original
ActualClosedScalarKey and StageExponent numbering on this shape. -/
def firstFiniteRegroupHeld {Z:Type}(uf:ℂ)
    (hR:∀k,0≤rawWeight k)(hJ:∀k,0≤jWeight k):ActualHeldPathFamily Z (Slot M) (Slot M):=
  let F:=firstFiniteRegroupPath step row Ustar cut rawKeep Jkeep rawValue rawRoot rawWeight
    (firstFiniteActualJValue step row Ustar cut) jWeight uf hR hJ
  ⟨F,fun _=>F.coef⟩

def firstFiniteRegroupCompleteScalar {Z:Type}
    (R Log:ActualHeldPathFamily Z (Slot M) (Slot M))(uf:ℂ)
    (hR:∀k,0≤rawWeight k)(hJ:∀k,0≤jWeight k):ActualHeldPathFamily Z (Slot M) (Slot M):=
  actualHeldPathAdd432 (actualHeldPathAdd432 R Log)
    (firstFiniteRegroupHeld step row Ustar cut rawKeep Jkeep rawValue rawRoot rawWeight
      jWeight uf hR hJ)

/-- Actual literal first Scl, same external U and original
coarse repair record. No arbitrary raw-value or J-value
callback at this final caller. -/
def actualFirstRegroupedScalarSource432 {Z:Type}{CoarseCell:Type}
    (mesh:ActualFirstChildMeshFamily432 step)(U:Config M.val)(v:ActualPhysicalRowScalars)
    (gc:Site M.val→SU2)(CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (aC:ℝ)(fitC:CoarseCell→Site M.val→SU2)
    (X3:(ActualClassicalC3CoverKey432 M×ActualStationaryHChannel)→Finset (Paper.Lattice M))
    (X4:(ActualClassicalC4CoverKey432 M×ActualStationaryHChannel)→Finset (Paper.Lattice M))
    (R Log:ActualHeldPathFamily Z (Slot M) (Slot M))(uf:ℂ)
    (hR:∀k,0≤rawWeight k)(hJ:∀k,0≤jWeight k):ActualHeldPathFamily Z (Slot M) (Slot M):=
  firstFiniteRegroupCompleteScalar step row
    (actualNativeFieldToPaper M cut (actualOccupiedReferenceField U gc CC aC fitC))
    cut rawKeep Jkeep
    (actualFirstOutputSclValue432 step mesh row cut U v X3 X4)
    (actualFirstOutputSclRoot432 step mesh row cut) rawWeight jWeight R Log uf hR hJ

end Step17Source.Occupied.Marked.OlderReferenceFirst
