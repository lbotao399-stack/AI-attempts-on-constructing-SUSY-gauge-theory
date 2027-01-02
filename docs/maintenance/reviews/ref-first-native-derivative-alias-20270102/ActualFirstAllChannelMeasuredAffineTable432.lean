import ActualFirstSignedPhysicalColumnCore432
import ActualPhysicalRowMatrixRegistration432

/-! Partial literal source replacement for the missing measured table
module. Preserve caller's exact record type and stationary fields.
This module is an unelaborated proposal: upstream aliases and
remaining measured Gram/row wrappers must also be supplied. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "B" => RegisteredBond M.val
local notation "F" => RegisteredFace (N*2).val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Signed reference fine copy is precisely the first raw signed
pullback about the actual MID center, not an ordinary grid shortcut. -/
def actualFirstReferenceUcopy432 (centerMID:Paper.Lattice N)
    (Ucopy:Paper.GaugeField(N*2))(h:H):Paper.GaugeField(N*2):=
  actualFirstSignedFinePullFieldAt432 N h centerMID Ucopy

structure ActualFirstProtectedReferenceTable432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutN centerMID:Paper.Lattice N)(Ucopy:Paper.GaugeField(N*2)) where
  data:H→B→ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J
  rootL:∀h b,(data h b).rootL=fineCenter step.L step.hL hNM b.1
  rootR:∀h b,(data h b).rootR=fineCenter step.L step.hL hNM (advance b.1 b.2)
  axis:∀h b,(data h b).axis=b.2
  stationaryL:∀h b,
    let D:=data h b
    let Vbar:=sourceConfig N cutN (Paper.fermionLinks (actualFirstReferenceUcopy432 N centerMID Ucopy h))
    actualFrameY Vbar (actualOrderedFrameTable D.rootL D.lift D.σL) 0 D.zL=0
  stationaryR:∀h b,
    let D:=data h b
    let Vbar:=sourceConfig N cutN (Paper.fermionLinks (actualFirstReferenceUcopy432 N centerMID Ucopy h))
    actualFrameY Vbar (actualOrderedFrameTable D.rootR D.lift D.σR) 0 D.zR=0

variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {cutN centerMID:Paper.Lattice N}{Ucopy:Paper.GaugeField(N*2)}
variable (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN centerMID Ucopy)

def actualFirstMeasuredReferencePredictorMatrix432(h:H)(b:B):Mat2:=
  actualFirstReferencePredictorMatrix432 N cutN
    (actualFirstReferenceUcopy432 N centerMID Ucopy h) (T.data h b)

def actualFirstMeasuredReferenceDQ432(h:H)(b:B)(c:Fin 3)(q:FineCol N):ℝ:=
  actualFirstReferenceDQValue432 N cutN
    (actualFirstReferenceUcopy432 N centerMID Ucopy h) (T.data h b) c q

def actualFirstFlatBondRecord432 {L J:ℕ}(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    ActualFirstProtectedBondRecord432 N (I:=I) L J :=
  {D with zL:=0,zR:=0}

def actualFirstMeasuredFlatReferenceDQ432(h:H)(b:B)(c:Fin 3)(q:FineCol N):ℝ:=
  actualFirstReferenceDQValue432 N cutN (Paper.trivialField(N*2))
    (actualFirstFlatBondRecord432 N (T.data h b)) c q

def actualFirstMeasuredReferencePotentialB432(h:H)(b:B):Finset(FineLink N):=
  let D:=T.data h b
  actualFirstReferenceNoisePotential432 N cutN D.rootL D.rootR D.lift step.L step.J D.axis

/-- Every retained ell endpoint on the actual finite lifted route
roster (all face types), not just a minimal displacement or a
numerically nonzero matrix entry. -/
def actualFirstKeptEllEndpoints432 {n:ℕ}[NeZero n](R:ℕ)(p:RegisteredFace n):
    Finset (RegisteredFace n):=by
  classical
  exact Finset.univ.filter fun q=>∃d:Fin 4→Fin (2*R+1),
    (canonicalRoute (boundedLiftVector R d)).length≤R ∧
    endSigned p.1 (canonicalRoute (boundedLiftVector R d))=q.1

def actualFirstReferenceFineNativePotential432 (R:ℕ)(p:F):Finset(Link (N*2).val):=
  (insert p (actualFirstKeptEllEndpoints432 R p)).biUnion fun q=>
    (routeStoredLinks q.1 (nativeSelectedFaceRoute (orderedFaceAxis q.2 0)
      (orderedFaceAxis q.2 1))).toFinset

def actualFirstReferenceFinePhysicalPotential432 (cutFine:Paper.Lattice(N*2))(R:ℕ)(p:F):
    Finset(FineLink N):=
  (actualFirstReferenceFineNativePotential432 N R p).image
    (fun e=>(siteEquiv (N*2) cutFine e.1,e.2))

def actualFirstSignedFineParentPotential432 (cutFine:Paper.Lattice(N*2))
    (center:Paper.Lattice N)(R:ℕ)(h:H)(p:F):Finset(FineLink N):=
  (actualFirstReferenceFinePhysicalPotential432 N cutFine R p).image
    (actualFirstSignedFineStoredAt432 N h center)

def actualFirstSignedNoiseParentPotential432
    (center:Paper.Lattice N)(pot:H→B→Finset(FineLink N))(h:H)(b:B):Finset(FineLink N):=
  (pot h b).image (actualFirstSignedFineStoredAt432 N h center)

def actualFirstMeasuredPhysicalPredictor432(cutOut:Paper.Lattice M)
    (hUnit:∀b:B,∃u:Paper.SU2,u.val=actualFirstMeasuredReferencePredictorMatrix432 N M T
      actualFirstIdentityChannel432 b):Paper.GaugeField M:=
  fun e=>Classical.choose (hUnit ((siteEquiv M cutOut).symm e.1,e.2))

/-- Exact copied physical Input, both fine arguments SAME signed
copy, output W and identity physical Q mean pulled through actual
stored signed map about the actual output center. -/
def actualFirstSignedCopiedInput432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(cutFine:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
    (centerMID:Paper.Lattice N)(centerOut:Paper.Lattice M)
    (Ucopy:Paper.GaugeField(N*2))(W Q:Paper.GaugeField M)(R:ℕ)(h:H):
    Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K):=
  let u:=sourceConfig (N*2) cutFine (actualFirstReferenceUcopy432 N centerMID Ucopy h)
  registeredFirstInput N M hard soft step v cutFine cutN u u
    (sourceConfig M cutOut (actualFirstSignedMidPullFieldAt432 M h centerOut W))
    (sourceConfig M cutOut (actualFirstSignedMidPullFieldAt432 M h centerOut Q)) R

end Step17Source.Occupied.HardTwo
