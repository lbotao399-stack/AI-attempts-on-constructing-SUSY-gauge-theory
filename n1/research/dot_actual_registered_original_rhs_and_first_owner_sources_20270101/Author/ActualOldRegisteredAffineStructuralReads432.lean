import ActualOldRegisteredSixEnergyReadAgreement432
import B7ActualOldSelectedAffineNativeChartTotal432
import ActualOldReversePhysicalFrozenRoster432

/-! Exact actual old Total selected affine source roster. Physical
copied links, held V, normalized COPIED Qbar, actual frozen UF and
active/completed-mean physical columns remain different inputs.
The row a has the original signed channel; q is already the common
physical stored coordinate. No numerical zero pruning. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  ActualGeneratedAffineMask851 ActualGeneratedSeedGeometry851
  ActualOldReversePhysicalOwnerGeometryValues432 NativeSchwartz
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "H" => ActualFirstSignedChannel432
local notation "Row" => ActualOldAllChannelInputRow432 N M
local notation "Col" => ActualOldFineCol432 N.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)(R:ℕ)

structure ActualOldAffineReadPacket432(N M:ℕ+) where
  copied:Finset (Link N.val):=∅
  held:Finset (Link M.val):=∅
  qbar:Finset (Link M.val):=∅
  frozen:Finset (Link N.val):=∅
  columns:Finset (Link N.val×Fin 3):=∅
  mean:Finset (Link N.val×Fin 3):=∅

def actualOldAffinePacketUnion432(A B:ActualOldAffineReadPacket432 N M):ActualOldAffineReadPacket432 N M:=
  ⟨A.copied∪B.copied,A.held∪B.held,A.qbar∪B.qbar,A.frozen∪B.frozen,A.columns∪B.columns,A.mean∪B.mean⟩

def actualOldAffinePacketBiUnion432{K:Type}(s:Finset K)(P:K→ActualOldAffineReadPacket432 N M):
    ActualOldAffineReadPacket432 N M:=
  ⟨s.biUnion (fun k=>(P k).copied),s.biUnion (fun k=>(P k).held),s.biUnion (fun k=>(P k).qbar),
   s.biUnion (fun k=>(P k).frozen),s.biUnion (fun k=>(P k).columns),s.biUnion (fun k=>(P k).mean)⟩

local infixl:65 " ∪ₐ " => actualOldAffinePacketUnion432
local notation "physF" => fun h=>actualOldOrdinarySignedNativeStored432 cutF h
local notation "physC" => fun h=>actualOldOrdinarySignedNativeStored432 cutC h

/-- Exact original selection possible link set (same old
owner chart used in actual generated owner geometry). -/
def actualOldAffinePotentialPhysical432(a:Row):Finset (Link N.val):=
  match a.2 with
  | .inl p=>actualOldOrdinaryPhysicalFinePotential432 cutF a.1 R p.1
  | .inr b=>T.physicalDQReads a.1 b.1

/-- Actual source for each fixed physical left derivative.
The q coordinate is the true physical q; only its signed inverse
is used to select possible dF arguments. The physical gauge
adjoint on a reversed column reads copied q itself.
Measured dQ depends on the entire actual protected table. -/
def actualOldAffineLRead432(a:Row)(q:Col):ActualOldAffineReadPacket432 N M:=by
  classical
  exact if q.1∈actualOldAffinePotentialPhysical432 T R a then
    {copied:={q.1}∪(match a.2 with
      | .inl p=>if p.2.1=0 then (actualOldRegisteredFaceReads432 p.1).image (physF a.1)
        else (Finset.univ.filter (fun f:F=>actualOldSameLevelPossible432 R p.1.1 f.1 ∧
          q.1∈(actualOldRegisteredFaceReads432 f).image (physF a.1))).biUnion
          (fun f=>(actualOldSameLevelEntryReads432 R p.1.1 f.1∪actualOldRegisteredFaceReads432 f).image (physF a.1))
      | .inr b=>T.physicalDQReads a.1 b.1)}
  else {}

/-- Actual offset sqrt w(eAll−pull). All raw-U reads of the
bare physical row become the copied field; Qbar uses its one
physical identity normalized connector. No moving raw Q reads. -/
def actualOldAffineOffsetRead432(tc rsel:ℝ)(a:Row):ActualOldAffineReadPacket432 N M:=
  let P:=actualOldReadUnion432 (actualOldEAllRead432 R a.2)
    (actualOldPullRead432 step R tc rsel a.2)
  {copied:=(P.raw∪P.copied).image (physF a.1),
   held:=P.coarse.image (physC a.1),
   qbar:=P.predictor.image (physC a.1)}

def actualOldAffineQbarCopiedReads432(P:ActualOldAffineReadPacket432 N M):Finset (Link N.val):=
  P.qbar.biUnion (T.physicalDQReads actualFirstIdentityChannel432)

variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)

/-- Exact frozen contribution f depends on actual offset and
every possible physical column which is in true actualFrozenLink.
Original selection mask is held and its query metadata separate. -/
def actualOldAffineFrozenPotential432(a:Row):Finset (Link N.val):=
  (actualOldAffinePotentialPhysical432 T R a).filter (fun e=>actualFrozenLink sites step.L r tree e)

def actualOldAffineActivePotential432(a:Row):Finset Col:=
  ((actualOldAffinePotentialPhysical432 T R a).filter (fun e=>actualActiveLink sites step.L r tree e)).product Finset.univ

def actualOldAffineFRead432(tc rsel:ℝ)(a:Row):ActualOldAffineReadPacket432 N M:=
  let fr:=actualOldAffineFrozenPotential432 T R sites r tree a
  actualOldAffineOffsetRead432 (step:=step) (cutF:=cutF) cutC R tc rsel a ∪ₐ
    actualOldAffinePacketBiUnion432 (fr.product (Finset.univ:Finset (Fin 3)))
      (actualOldAffineLRead432 T R a) ∪ₐ {copied:=fr,frozen:=fr}

def actualOldAffineCurrentRowRead432(tc rsel:ℝ)(a:Row):ActualOldAffineReadPacket432 N M:=
  let P:=actualOldAffineActivePotential432 T R sites r tree a
  actualOldAffineFRead432 T cutC R sites r tree tc rsel a ∪ₐ
    actualOldAffinePacketBiUnion432 P (actualOldAffineLRead432 T R a) ∪ₐ {columns:=P,mean:=P}

def actualOldAffineMeanRowRead432(tc rsel:ℝ)(a:Row):ActualOldAffineReadPacket432 N M:=
  let P:=actualOldAffineActivePotential432 T R sites r tree a
  actualOldAffineFRead432 T cutC R sites r tree tc rsel a ∪ₐ
    actualOldAffinePacketBiUnion432 P (actualOldAffineLRead432 T R a) ∪ₐ {mean:=P}

def actualOldAffineRowSelected432(a:Row):Bool:=
  match a.2 with
  | .inl p=>actualOldOrdinarySelectFine432 (step:=step) (cutF:=cutF) sites r tree R a.1 p.1
  | .inr b=>actualOldOrdinarySelectNoise432 T sites r tree a.1 b.1

/-- Actual selected column incidence: every true possible
selected row, all 384 channels. Matrix entries use L, source
uses the actual affine f; window closure then uses this
primitive incidence and the original fixed physical window
registry, never arbitrary recursive norm-based pruning. -/
def actualOldAffineColumnPrimitiveRead432(tc rsel:ℝ)(q:Col):ActualOldAffineReadPacket432 N M:=by
  classical
  exact actualOldAffinePacketBiUnion432 (Finset.univ.filter (fun a:Row=>
    actualOldAffineRowSelected432 T R sites r tree a=true ∧
      q∈actualOldAffineActivePotential432 T R sites r tree a))
    (fun a=>actualOldAffineFRead432 T cutC R sites r tree tc rsel a ∪ₐ
      actualOldAffinePacketBiUnion432 (actualOldAffineActivePotential432 T R sites r tree a)
        (actualOldAffineLRead432 T R a))

end
end Step17Source.Occupied.Marked
