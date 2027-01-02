import ActualFirstCompoundPositiveRowsCoherent432
import ActualOldNativeFirstNativeRegisteredMStructural432
import ActualOldNativeHeldRegisteredWithQRead432
/-! Exact p203 first registered declaration prefix, preserving the full
original first M_f,N_h,N_s,M_n and raw/coarse ell. Omit already canonical
literal RegisteredFace/orderedFaceAxis, registeredFaceDistance/residue,
and registeredHardParity; ordinary M_f/Input unrelated to this first
caller are not replayed. -/
/-! Actual generated physical positive row matrices on the literal periodic
face/bond bank. Reference positive orientations only: an oriented
channel must transport this presentation (including path/base shifts),
not select a new shortest path. Source-only, no analytic bound claimed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix

abbrev RegisteredBond (m:ℕ):=Link m
abbrev RegisteredComplement (m:ℕ):=Site m × HistComplement × Fin 3
abbrev RegisteredFirstComplement (N M:ℕ+):=
  (Site N.val × HistComplement × Fin 3) ⊕ RegisteredComplement M.val

def registeredDoubledFace (I:HistTwo)(j:Fin 2):HistDoubledTwo:=
  if j=0 then .inl I else .inr I

structure ActualPhysicalRowScalars where
  bf:ℝ
  t:ℝ
  bc:ℝ
  tc:ℝ
  rsel:ℝ

variable {n m:ℕ} [NeZero n] [NeZero m]

def registeredCellHit (p:NativeSite m)(z:LiftVector)(y:Site m):Prop:=
  ∀ i,p i+(z i:ZMod m)=toNativeSite y i

def registeredMixedDisplacement (L:ℕ)(r z:LiftVector):LiftVector:=
  fun i=>(L:ℤ)*z i-r i

/-- Native output same-level blocks use the same physical W and physical
length cutoff transported to output units, not a flat norm replacement. -/
def registeredOutEll (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(W:Config m)(Rout:ℕ):
    Matrix (RegisteredFace m×Fin 3) (RegisteredFace m×Fin 3) ℝ:=
  fun a b=>actualCanonicalGaugeCoefficient
    (restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step)
      c.σout c.cdout c.outRoot)) W Rout a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2

def registeredMn (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(W:Config m)(Rout:ℕ)
    (a:BC (RegisteredBond m))(b:CC (RegisteredFace m)):ℝ:=
  actualCanonicalGaugeCoefficient (restrictActualRealMomentum (actualOrdinaryMn S step c))
    W Rout a.1.1 b.1.1 a.1.2 (registeredDoubledFace b.1.2 b.2.1) a.2 b.2.2

def registeredN (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(W:Config m)(Rout:ℕ)
    (a:RegisteredComplement m)(b:CC (RegisteredFace m)):ℝ:=
  actualCanonicalGaugeCoefficient (restrictActualRealMomentum (actualOrdinaryN S step c))
    W Rout a.1 b.1.1 a.2.1 (registeredDoubledFace b.1.2 b.2.1) a.2.2 b.2.2

variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- Actual first physical fine row in the true hard-mid root chart. -/
def registeredFirstMf
    (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (Ubar:Config (N*2).val)(R:ℕ)(x:Site (N*2).val)(y:Site M.val)
    (a b:HistDoubledTwo)(ca cb:Fin 3):ℝ:=by
  classical
  exact ∑u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    let px:=siteEquiv (N*2) cutFine x
    let mid:Site N.val:=(siteEquiv N cutN).symm (hardMidParent N px)
    let re:=registeredResidue step.L step.hL mid
    let r:=actualCenteredMidResidue step.L re
    let e:=registeredHardParity N px
    if registeredCellHit (nativeCenteredParent step.L mid) z y then
      actualFirstMfPhysicalPath h s step z Ubar R x
        (canonicalRoute (fun i=>2*registeredMixedDisplacement step.L r z i-((e i).val:ℤ)))
        ((re,e),a) b ca cb else 0

/-- MID complement row retains its own actual hard-cell root. It is
not duplicated onto sixteen fictitious hard fine rows. -/
def registeredFirstNh
    (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (Ubar:Config (N*2).val)(R:ℕ)(x:Site N.val)(y:Site M.val)
    (a:HistComplement)(b:HistDoubledTwo)(ca cb:Fin 3):ℝ:=by
  classical
  exact ∑u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    let re:=registeredResidue step.L step.hL x
    let r:=actualCenteredMidResidue step.L re
    let fx:Site (N*2).val:=(siteEquiv (N*2) cutFine).symm
      (Paper.fineSite (siteEquiv N cutN x))
    if registeredCellHit (nativeCenteredParent step.L x) z y then
      actualFirstNhPhysicalPath h s step z Ubar R fx
        (canonicalRoute (fun i=>2*registeredMixedDisplacement step.L r z i))
        (re,a) b ca cb else 0

/-- Literal first compound actual Input. The raw fine U is the hard2
assembled physical field; W is not the MID field; Q is selected
actual soft noise predictor. Physical fit N=L*M and all cut endpoint
identities belong to the actual chart. Ordinary and first share exactly
the same final soft row constants. -/
def registeredFirstInput
    (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (U Ubar:Config (N*2).val)(W:Config M.val)(Q:RegisteredBond M.val→SU2)(R:ℕ):
    @XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace (N*2).val) (RegisteredBond M.val)
      (RegisteredFace M.val) (RegisteredFirstComplement N M) (N*2).val M.val where
  U:=U
  V:=W
  fx:=Prod.fst
  fμ:=fun a=>orderedFaceAxis a.2 0
  fν:=fun a=>orderedFaceAxis a.2 1
  cx:=Prod.fst
  cμ:=fun a=>orderedFaceAxis a.2 0
  cν:=fun a=>orderedFaceAxis a.2 1
  bond:=id
  Q:=Q
  cd:=h.cdfine
  bf:=v.bf
  t:=v.t
  κ:=step.κ
  cdc:=s.cdout
  bc:=v.bc
  tc:=v.tc
  rsel:=v.rsel
  df:=registeredFaceDistance
  dc:=registeredFaceDistance
  ell:=fun a b=>actualCanonicalGaugeCoefficient
    (restrictActualRealMomentum (actualHardFineEllPhysical h))
      U R a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2
  ellc:=registeredOutEll actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s)
    W (R/(2*step.L))
  M:=fun a b=>match a with
    | .inl f=>registeredFirstMf N M h s step cutFine cutN Ubar R f.1.1 b.1.1
        (registeredDoubledFace f.1.2 f.2.1) (registeredDoubledFace b.1.2 b.2.1) f.2.2 b.2.2
    | .inr q=>registeredMn actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s)
        W (R/(2*step.L)) q b
  N:=fun a b=>match a with
    | .inl r=>registeredFirstNh N M h s step cutFine cutN Ubar R r.1 b.1.1 r.2.1
        (registeredDoubledFace b.1.2 b.2.1) r.2.2 b.2.2
    | .inr r=>registeredN actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s)
        W (R/(2*step.L)) r b
end Step17Source.Occupied.HardTwo


/-! Original first registered physical source reentry. Same literal
first compound Fourier symbols, exact complete original M/N and
raw fine ell; no independently fitted matrix. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
variable (v:ActualPhysicalRowScalars)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable (U Ubar:Config (N*2).val)(W:Config M.val)(Q:Config M.val)(R:ℕ)
def actualFirstNativeRegisteredMfSymbol432:FlatSymbol (ActualFirstWholeMixedRow432 step.L) ActualFirstDoubledTwo432:=
  restrictActualRealMomentum (actualFirstCompoundMfCell h s step)
def actualFirstNativeRegisteredMnSymbol432:FlatSymbol (Fin 4) ActualFirstDoubledTwo432:=
  restrictActualRealMomentum (actualOrdinaryMn actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s))
def actualFirstRegisteredFineEllSymbol432:FlatSymbol HistTwo HistTwo:=
  restrictActualRealMomentum (actualHardFineEllPhysical h)
theorem actualFirstNativeRegisteredMfReentry432(x:Site (N*2).val)(y:Site M.val)
    (a b:ActualFirstDoubledTwo432)(ca cb:Fin 3):
    actualFirstNativeRegisteredMixedEntry432 N M step.L step.hL cutF cutN R
      (actualFirstNativeRegisteredMfSymbol432 h s step) Ubar x y a b ca cb=
    registeredFirstMf N M h s step cutF cutN Ubar R x y a b ca cb:=rfl
theorem actualFirstNativeRegisteredMReentry432:
    actualFirstNativeRegisteredM432 N M step.L step.hL cutF cutN R
      (actualFirstNativeRegisteredMfSymbol432 h s step)
      (actualFirstNativeRegisteredMnSymbol432 h s step) Ubar W=
    (registeredFirstInput N M h s step v cutF cutN U Ubar W Q R).M:=by
  funext i q
  cases i with
  | inl p=>rfl
  | inr e=>rfl
theorem actualFirstRegisteredInputWithQEq432(U0:Config (N*2).val)(Q0:Config M.val):
    actualOldNativeHeldRegisteredInputWithQ432
      (registeredFirstInput N M h s step v cutF cutN U0 Ubar W Q0 R)
      (actualFirstRegisteredFineEllSymbol432 h) R U Q=
    registeredFirstInput N M h s step v cutF cutN U Ubar W Q R:=rfl
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRegisteredMfReentry432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRegisteredMReentry432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRegisteredInputWithQEq432
