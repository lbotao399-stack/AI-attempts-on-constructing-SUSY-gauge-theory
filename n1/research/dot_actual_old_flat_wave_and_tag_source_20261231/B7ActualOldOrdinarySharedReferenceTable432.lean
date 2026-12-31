import B7ActualOldDirectReferenceDQ432
import Step05ActualFirstSharedProtectedSitePsi432
import ActualFirstSignedPhysicalStoredRead432
import ActualOccupiedHeldPhysicalRepairPair432

/-! Actual original ordinary old copied-field shared signed site
table. Direct native N field, not hard-two. The generic signed
single-lattice coordinate map from earlier MID utilities applies
here to ordinary physical N; no hard half transport is used.
Source only; actual protected minimizing/selection and signed
label covariance are the genuine original receipts. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualPredictorTrueMean851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432

def actualOldOrdinaryCopyPaper432 (step:ActualOrdinaryHistoryStep)
    (cutF:Paper.Lattice N)(V:Config M.val):Paper.GaugeField N:=
  actualNativeFieldToPaper N cutF (actualOldOrdinaryCopiedField432 N step.L V)

/-- Exact cut-aligned native ordinary pivot, the physical zero
root is at cutF+1 in Paper storage. The single-grid signed
pullback takes actual predecessor on a negative axis. -/
def actualOldOrdinarySignedCopyNative432 (step:ActualOrdinaryHistoryStep)
    (cutF:Paper.Lattice N)(V:Config M.val)(h:H):Config N.val:=
  sourceConfig N cutF (actualFirstSignedMidPullFieldAt432 N h
    (cutF+1) (actualOldOrdinaryCopyPaper432 step cutF V))

theorem actualOldOrdinarySignedCopyIdentity432
    (step:ActualOrdinaryHistoryStep)(cutF:Paper.Lattice N)(V:Config M.val):
    actualOldOrdinarySignedCopyNative432 step cutF V actualFirstIdentityChannel432=
      actualOldOrdinaryCopiedField432 N step.L V:=by
  have he:actualFirstSignedMidPullFieldAt432 N actualFirstIdentityChannel432 (cutF+1)
      (actualOldOrdinaryCopyPaper432 step cutF V)=actualOldOrdinaryCopyPaper432 step cutF V:=by
    funext e
    rcases e with ⟨x,i⟩
    simp [actualFirstSignedMidPullFieldAt432,actualFirstSignedMidStoredAt432,
      actualFirstSignedMidSiteAt432,actualFirstSignedSite432,actualFirstIdentityChannel432]
  unfold actualOldOrdinarySignedCopyNative432
  rw [he]
  exact actualNativeFieldToPaper_reindex N cutF (actualOldOrdinaryCopiedField432 N step.L V)

def actualOldOrdinarySignedStoredInv432 (h:H)(center:Paper.Lattice N)
    (e:CoarseLink N):CoarseLink N:=
  let i:=h.1.symm e.2
  let y:=if h.2 i then e.1 else e.1+Paper.unitStep e.2
  (center+actualFirstSignedSiteInv432 h (y-center),i)

theorem actualOldOrdinarySignedStoredInv_left432 (h:H)(center:Paper.Lattice N)
    (e:CoarseLink N):
    actualOldOrdinarySignedStoredInv432 h center
      (actualFirstSignedMidStoredAt432 N h center e)=e:=by
  rcases e with ⟨x,i⟩
  cases hs:h.2 i <;> simp [actualOldOrdinarySignedStoredInv432,
    actualFirstSignedMidStoredAt432,actualFirstSignedMidSiteAt432,hs,
    actualFirstSignedSiteInv_left432]

theorem actualOldOrdinarySignedStoredInv_right432 (h:H)(center:Paper.Lattice N)
    (e:CoarseLink N):
    actualFirstSignedMidStoredAt432 N h center
      (actualOldOrdinarySignedStoredInv432 h center e)=e:=by
  rcases e with ⟨x,j⟩
  cases hs:h.2 (h.1.symm j) <;> simp [actualOldOrdinarySignedStoredInv432,
    actualFirstSignedMidStoredAt432,actualFirstSignedMidSiteAt432,hs,
    actualFirstSignedSiteInv_right432]

/-- Exact native/paper stored-link permutation with actual cut
and actual H channel. It is not a fresh choice of parent cell. -/
def actualOldOrdinarySignedNativeStored432
    (cutF:Paper.Lattice N)(h:H)(e:Link N.val):Link N.val:=
  let p:=actualFirstSignedMidStoredAt432 N h (cutF+1) (siteEquiv N cutF e.1,e.2)
  ((siteEquiv N cutF).symm p.1,p.2)

def actualOldOrdinarySignedNativeStoredInv432
    (cutF:Paper.Lattice N)(h:H)(e:Link N.val):Link N.val:=
  let p:=actualOldOrdinarySignedStoredInv432 h (cutF+1) (siteEquiv N cutF e.1,e.2)
  ((siteEquiv N cutF).symm p.1,p.2)

theorem actualOldOrdinarySignedNativeStoredInv_left432
    (cutF:Paper.Lattice N)(h:H)(e:Link N.val):
    actualOldOrdinarySignedNativeStoredInv432 cutF h
      (actualOldOrdinarySignedNativeStored432 cutF h e)=e:=by
  simp [actualOldOrdinarySignedNativeStoredInv432,actualOldOrdinarySignedNativeStored432,
    actualOldOrdinarySignedStoredInv_left432]

theorem actualOldOrdinarySignedNativeStoredInv_right432
    (cutF:Paper.Lattice N)(h:H)(e:Link N.val):
    actualOldOrdinarySignedNativeStored432 cutF h
      (actualOldOrdinarySignedNativeStoredInv432 cutF h e)=e:=by
  simp [actualOldOrdinarySignedNativeStoredInv432,actualOldOrdinarySignedNativeStored432,
    actualOldOrdinarySignedStoredInv_right432]

def actualOldOrdinarySignedInputColor432
    (Ubar:Config N.val)(cutF:Paper.Lattice N)(h:H)(e:Link N.val)(c d:Fin 3):ℝ:=
  let old:=actualOldOrdinarySignedNativeStoredInv432 cutF h e
  if h.2 old.2 then if d=c then 1 else 0
  else -(Paper.adjoint ((HeldHaar.ownerLink (Ubar e))⁻¹) d c).re

/-- Physical signed left coordinate is pulled back once; on a
negative channel edge it is −Ad(Ubar_e^{-1}) of the actual
color strike. This is the reference row derivative reentry, not
a multiplication by the physical outer noise mismatch. -/
def actualOldOrdinaryPhysicalColumn432
    (Ubar:Config N.val)(cutF:Paper.Lattice N)(h:H)
    (D:(Link N.val×Fin 3)→ℝ)(q:Link N.val×Fin 3):ℝ:=
  ∑ d:Fin 3,actualOldOrdinarySignedInputColor432 Ubar cutF h q.1 q.2 d*
    D (actualOldOrdinarySignedNativeStoredInv432 cutF h q.1,d)

theorem actualOldOrdinaryPhysicalColumnOutside432
    (Ubar:Config N.val)(cutF:Paper.Lattice N)(h:H)
    (P:Finset (Link N.val))(D:(Link N.val×Fin 3)→ℝ)
    (hD:∀e d,e∉P→D (e,d)=0)(q:Link N.val×Fin 3)
    (hq:q.1∉P.image (actualOldOrdinarySignedNativeStored432 cutF h)):
    actualOldOrdinaryPhysicalColumn432 Ubar cutF h D q=0:=by
  have hn:actualOldOrdinarySignedNativeStoredInv432 cutF h q.1∉P:=fun hp=>
    hq (Finset.mem_image.mpr ⟨_,hp,actualOldOrdinarySignedNativeStoredInv_right432 cutF h q.1⟩)
  unfold actualOldOrdinaryPhysicalColumn432
  apply Finset.sum_eq_zero
  intro d _
  rw [hD _ _ hn,mul_zero]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- One true actual frame per signed site. A bond's endpoints
are the two entries of THIS site table; no duplicate fit. The
actual table is indexed by the SAME coarse V and its literal
ordinary copied field. Root/member/lift and real stationary
conditions retain genuine finite protected data. -/
structure ActualOldOrdinarySharedReferenceTable432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutF:Paper.Lattice N)(V:Config M.val) where
  sites:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I)
  stationary:∀h:H,∀y:Site M.val,
    actualFrameY (actualOldOrdinarySignedCopyNative432 step cutF V h)
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y)
      (sites h).lift ((sites h).order y)) 0 ((sites h).z y)=0

variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
    {cutF:Paper.Lattice N}{V:Config M.val}

namespace ActualOldOrdinarySharedReferenceTable432
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)

def bond (h:H)(b:Link M.val):ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J:=
  actualFirstSharedSiteBondRecord432 N M step.L step.J (T.sites h) step.hL hNM b

def predictorMatrix (h:H)(b:Link M.val):Mat2:=
  actualOldDirectReferencePredictorMatrix432 N
    (actualOldOrdinarySignedCopyNative432 step cutF V h) (T.bond h b)

def referenceDQ (h:H)(b:Link M.val)(c:Fin 3)(q:Link N.val×Fin 3):ℝ:=
  actualOldDirectReferenceDQValue432 N
    (actualOldOrdinarySignedCopyNative432 step cutF V h) (T.bond h b) c q

def referenceDQReads (h:H)(b:Link M.val):Finset (Link N.val):=
  actualOldDirectReferenceDQReads432 N (T.bond h b)

def physicalDQReads (h:H)(b:Link M.val):Finset (Link N.val):=
  (T.referenceDQReads h b).image (actualOldOrdinarySignedNativeStored432 cutF h)

def physicalDQ (h:H)(b:Link M.val)(c:Fin 3)(q:Link N.val×Fin 3):ℝ:=
  actualOldOrdinaryPhysicalColumn432 (actualOldOrdinaryCopiedField432 N step.L V)
    cutF h (T.referenceDQ h b c) q

theorem physicalDQOutside (h:H)(b:Link M.val)(c:Fin 3)(q:Link N.val×Fin 3)
    (hq:q.1∉T.physicalDQReads h b):T.physicalDQ h b c q=0:=by
  apply actualOldOrdinaryPhysicalColumnOutside432 _ _ _ (T.referenceDQReads h b)
  · intro e d he
    exact actualOldDirectReferenceDQValueOutside432 N _ _ _ _ he
  · exact hq

def connector (h:H)(b:Link M.val)(d:ActualFirstVariableOffsetChoice step.L step.J):SU2:=
  actualOldDirectReferenceConnectorGroup432 N
    (actualOldOrdinarySignedCopyNative432 step cutF V h) (T.bond h b) d

/-- Same actual identity-channel normalized physical predictor
group. Strict actual protected mean provides hUnit, not a
second separately supplied physical Q. -/
def physicalPredictor
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0):Config M.val:=
  fun b=>normalizedGroup (actualAvg (T.connector actualFirstIdentityChannel432 b)
    (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))) (hnz b)

/-- Exact same matrix predictor from the true nonzero group mean.
This is the protected local identity channel, not an independently
fitted Q supplied to the selected row builder. -/
theorem physicalPredictorMatrix
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)(b:Link M.val):
    fundamental (T.physicalPredictor hnz b)=T.predictorMatrix actualFirstIdentityChannel432 b:=by
  rw [predictorMatrix,actualOldDirectReferencePredictorMatrix432,
    actualFirstProtectedConnectorGroupMeanMatrix432]
  unfold physicalPredictor
  rw [←actualFirstProtectedNormalizedGroupMatrix432]
  congr 1
  simp only [connector,actualOldDirectReferenceConnectorGroup432,Finset.smul_sum]
  push_cast
  rfl

/-- The original full H signed predictor branch covariance must
hold for the actual site choices and tested minimizing/nonzero
branch. This receipt is on one physical group field, not
independent normalizing choices per channel. -/
def signedPredictorReceipt
    (cutC:Paper.Lattice M)
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0):Prop:=
  ∀h:H,∀b:Link M.val,
    (actualFirstSignedMidPullFieldAt432 M h (cutC+1)
      (actualNativeFieldToPaper M cutC (T.physicalPredictor hnz))
      (siteEquiv M cutC b.1,b.2)).val=T.predictorMatrix h b

end ActualOldOrdinarySharedReferenceTable432
end Step17Source.Occupied.Marked
