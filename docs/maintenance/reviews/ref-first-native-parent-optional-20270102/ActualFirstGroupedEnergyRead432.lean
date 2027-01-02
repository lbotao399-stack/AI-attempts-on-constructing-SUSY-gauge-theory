import ActualFirstRegisteredSixEnergyStructuralReads432
import Step05ActualFirstRegularEnergySelectedScalarReentry432
import ActualCompoundSelectedRowsWindows432
import ActualOldSignedPhysicalOrientedAnchor432
import Step05ActualFirstCompleteProjectedOccurrenceGraph432

/-! Exact first grouped raw/current and positive mean physical
read packet. Physical raw moving, copied/held/frozen, and
explicit current coordinates remain different; mean window reads
are held metadata, not recursively generated moving Used.
Native source candidate pending original imports. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualEnergyOccurrence851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairPathCompatibility851
open scoped BigOperators
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "A" => InputRow F B
local notation "Row" => H×A
local notation "P" => ActualOldRawEnergyReadPacket432 (N*2).val M.val

structure ActualFirstPhysicalEnergyRead432 (N M:ℕ+) where
  raw : Finset(FineLink N) := ∅
  copied : Finset(FineLink N) := ∅
  held : Finset(Link M.val) := ∅
  frozen : Finset(FineLink N) := ∅
  columns : Finset(FineCol N) := ∅
  mean : Finset(FineCol N) := ∅
  window : Finset(FineCol N) := ∅

def actualFirstEnergyReadUnion432(P Q:ActualFirstPhysicalEnergyRead432 N M):ActualFirstPhysicalEnergyRead432 N M:=
  ⟨P.raw∪Q.raw,P.copied∪Q.copied,P.held∪Q.held,P.frozen∪Q.frozen,
    P.columns∪Q.columns,P.mean∪Q.mean,P.window∪Q.window⟩
def actualFirstEnergyReadBiUnion432 {I:Type*}(s:Finset I)
    (f:I→ActualFirstPhysicalEnergyRead432 N M):ActualFirstPhysicalEnergyRead432 N M:=
  ⟨s.biUnion (fun i=>(f i).raw),s.biUnion (fun i=>(f i).copied),
    s.biUnion (fun i=>(f i).held),s.biUnion (fun i=>(f i).frozen),
    s.biUnion (fun i=>(f i).columns),s.biUnion (fun i=>(f i).mean),s.biUnion (fun i=>(f i).window)⟩
local infixl:65 " ∪ₚ " => actualFirstEnergyReadUnion432 N M

variable (step:ActualOrdinaryHistoryStep)(cutF:Paper.Lattice(N*2))
  (cutN:Paper.Lattice N)(cutC:Paper.Lattice M)(R:ℕ)(t tc rsel:ℝ)
variable (PF:H→F→Finset(FineLink N))(PB:H→B→Finset(FineLink N))

def actualFirstSignedFineEnergyMap432(h:H)(e:Link (N*2).val):FineLink N:=
  actualFirstSignedFineStoredAt432 N h (cutN+1) (siteEquiv (N*2) cutF e.1,e.2)

/-- Reference-positive raw path packet pulled by literal physical
signed predecessor, Q expands through complete hard-two physical
predictor footprint; tag/negative/selection metadata stays with
the original held chart and required source tests. -/
def actualFirstPhysicalRawPacket432(h:H)(p:P):ActualFirstPhysicalEnergyRead432 N M:=
  {raw:=p.raw.image (actualFirstSignedFineEnergyMap432 N cutF cutN h) ∪
       p.predictor.biUnion (PB h)
   copied:=p.copied.image (actualFirstSignedFineEnergyMap432 N cutF cutN h)
   held:=p.coarse.image (actualOldOrdinarySignedNativeStored432 cutC h)}

def actualFirstEnergyPotential432(a:Row):Finset(FineLink N):=
  match a.2 with
  | .inl p=>PF a.1 p.1
  | .inr b=>PB a.1 b.1

/-- Full original copied offset uses eAll−pull at actual copied
input, all Qbar raw dependencies transferred to copied only.
All possible dF/dQ coefficients use the true physical parent
potential before evaluating any coefficient. -/
def actualFirstEnergyAffineOffsetReads432(a:Row):ActualFirstPhysicalEnergyRead432 N M:=
  let ref:=actualOldReadUnion432 (actualOldEAllRead432 R a.2)
    (actualFirstPullReads432 N M step cutF cutN R tc rsel a.2)
  let p:=actualFirstPhysicalRawPacket432 N M cutF cutN cutC PB a.1 ref
  {copied:=p.raw∪p.copied∪actualFirstEnergyPotential432 N M PF PB a,
   held:=p.held}

variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset(NativeSite M.val))(r:ℝ)(tree:FineLink N→Bool)
def actualFirstEnergyAffineActive432(a:Row):Finset(FineCol N):=
  ((actualFirstEnergyPotential432 N M PF PB a).filter
    (actualCompoundActiveLink N M step.L sites cutN r tree)).product Finset.univ
def actualFirstEnergyAffineSelected432(a:Row):Bool:=
  actualCompoundSelectedRow N M step.L sites cutN r tree
    (fun a:Row=>actualFirstEnergyPotential432 N M PF PB a) a

def actualFirstEnergyAffineFReads432(a:Row):ActualFirstPhysicalEnergyRead432 N M:=
  let fr:=(actualFirstEnergyPotential432 N M PF PB a).filter
    (actualCompoundFrozenLink N M step.L sites cutN r tree)
  actualFirstEnergyAffineOffsetReads432 N M step cutF cutN cutC R tc rsel PF PB a ∪ₚ
    {copied:=fr,frozen:=fr}

variable (rad:ℕ)
/-- True complete literal selected row crossing any principal
column. Keep entire selected row, even if its actual numerical
coefficient vanishes. Its dependence is HELD. -/
def actualFirstEnergyMeanWindowReads432(q:FineCol N):ActualFirstPhysicalEnergyRead432 N M:=by
  classical
  let O:Finset(FineCol N):=(compoundFullWindowRoster N rad).patch q
  exact {window:=O} ∪ₚ actualFirstEnergyReadBiUnion432 N M
    (Finset.univ.filter (fun a:Row=>
      actualFirstEnergyAffineSelected432 N M step cutN PF PB sites r tree a=true ∧
        ∃j∈O,j∈actualFirstEnergyAffineActive432 N M step cutN PF PB sites r tree a))
    (fun a=>actualFirstEnergyAffineFReads432 N M step cutF cutN cutC R tc rsel
      PF PB sites r tree a)

def actualFirstEnergyAffineRead432(current:Bool)(a:Row):ActualFirstPhysicalEnergyRead432 N M:=by
  classical
  exact if actualFirstEnergyAffineSelected432 N M step cutN PF PB sites r tree a then
    let P:=actualFirstEnergyAffineActive432 N M step cutN PF PB sites r tree a
    actualFirstEnergyAffineFReads432 N M step cutF cutN cutC R tc rsel PF PB sites r tree a ∪ₚ
      {columns:=if current then P else ∅,mean:=P} ∪ₚ
      actualFirstEnergyReadBiUnion432 N M P
        (actualFirstEnergyMeanWindowReads432 N M step cutF cutN cutC R tc rsel PF PB sites r tree rad)
  else {}

/-- Grouped parent read uses the actual raw positive rows
and exactly its selected negative affine children. Original
positive mean key reads only its own held window source. -/
def actualFirstGroupedEnergyRead432 (key:ActualFirstRegularEnergyKey432 H F B C K):
    ActualFirstPhysicalEnergyRead432 N M:=by
  classical
  exact match key.2 with
  | .inl p=>
    actualFirstPhysicalRawPacket432 N M cutF cutN cutC PB key.1
      (actualFirstRawSixEnergyRead432 N M step cutF cutN R t tc rsel p) ∪ₚ
      actualFirstEnergyReadBiUnion432 N M
        (Finset.univ.filter (fun a:A=>actualFirstAffineParent432 (C:=C) (K:=K) a=p))
        (fun a=>actualFirstEnergyAffineRead432 N M step cutF cutN cutC R tc rsel
          PF PB sites r tree rad true (key.1,a))
  | .inr a=>actualFirstEnergyAffineRead432 N M step cutF cutN cutC R tc rsel
      PF PB sites r tree rad false (key.1,a)

/-- Direct adapter into original complete physical occurrence
graph. Held copied/frozen/window positions are structural
support, NOT moving raw query tokens. Mean and covariance
dependence carries its own source packet for coefficient reads. -/
variable {I:Type}[Fintype I][DecidableEq I]
variable (w:XuGap.Sprint19.Windows I (Link (N*2).val×Fin 3))
def actualFirstEnergyNativeLink432(e:FineLink N):Link (N*2).val:=
  ((siteEquiv (N*2) cutF).symm e.1,e.2)
def actualFirstEnergyNativeCol432(q:FineCol N):Link (N*2).val×Fin 3:=
  (actualFirstEnergyNativeLink432 N cutF q.1,q.2)

def actualFirstGroupedEnergySupportRecord432 (p:ActualFirstPhysicalEnergyRead432 N M)
    (guardRaw:Finset(Link (N*2).val))(guardCoarse:Finset(Link M.val))
    (originalStructural:Finset(NativeSite M.val)):
    ActualFirstCompleteSupportRecord432 N M (I:=I):=
  {reads:=p.raw.toList.map (fun e=>.raw (actualFirstEnergyNativeLink432 N cutF e)) ++
      p.held.toList.map (fun e=>.coarse e)
   guardRaw:=guardRaw
   guardCoarse:=guardCoarse
   structural:=originalStructural ∪
     ((p.copied∪p.frozen∪(p.window∪p.mean).image Prod.fst).biUnion
       (fun e=>actualFirstRawParentSites432 N M step.L cutF cutN
         (actualFirstEnergyNativeLink432 N cutF e)))
   explicitZ:=Finset.univ.filter (fun i=>w.loc i∈p.columns.image
       (actualFirstEnergyNativeCol432 N cutF))}

end Step17Source.Occupied.Marked

