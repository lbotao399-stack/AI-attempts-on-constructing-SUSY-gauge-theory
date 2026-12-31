import ActualFirstCompoundPositiveRowsSymbol432
import ActualFirstHardTwoOwnerInput432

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

abbrev RegisteredFace (n:ℕ):=Site n × HistTwo
abbrev RegisteredBond (m:ℕ):=Link m
abbrev RegisteredComplement (m:ℕ):=Site m × HistComplement × Fin 3
abbrev RegisteredFirstComplement (N M:ℕ+):=
  (Site N.val × HistComplement × Fin 3) ⊕ RegisteredComplement M.val

def orderedFaceAxis (I:HistTwo)(j:Fin 2):Fin 4:=
  if j=0 then I.val.min' (by
    have h:=I.property
    exact Finset.card_pos.mp (by omega))
  else I.val.max' (by
    have h:=I.property
    exact Finset.card_pos.mp (by omega))

def registeredDoubledFace (I:HistTwo)(j:Fin 2):HistDoubledTwo:=
  if j=0 then .inl I else .inr I

structure ActualPhysicalRowScalars where
  bf:ℝ
  t:ℝ
  bc:ℝ
  tc:ℝ
  rsel:ℝ

variable {n m:ℕ} [NeZero n] [NeZero m]

def registeredFaceDistance (x y:RegisteredFace n):ℝ:=
  XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
    (toNativeSite y.1) (toNativeSite x.1)

def registeredResidue (L:ℕ)(hL:0<L)(x:Site n):MidResidue L:=
  fun i=>⟨((coord x i).val+(L-1)/2)%L,Nat.mod_lt _ hL⟩

def registeredCellHit (p:NativeSite m)(z:LiftVector)(y:Site m):Prop:=
  ∀ i,p i+(z i:ZMod m)=toNativeSite y i

def registeredMixedDisplacement (L:ℕ)(r z:LiftVector):LiftVector:=
  fun i=>(L:ℤ)*z i-r i

/-- Complete canonical physical ordinary M_f entry on the actual
finite periodic roster. Each integer lifted displacement has exactly
one label; periodic endpoint equality is not a minimal-lift choice.
The inner physical path cutoff is checked before transport/product. -/
def registeredOrdinaryMf (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(c:ActualOrdinaryRowConstants)
    (Ubar:Config n)(R:ℕ)(x:Site n)(y:Site m)
    (a b:HistDoubledTwo)(ca cb:Fin 3):ℝ:=by
  classical
  exact ∑ u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
    if registeredCellHit (nativeCenteredParent step.L x) z y then
      actualOrdinaryMfPhysicalPath S step c r z Ubar R x
        (canonicalRoute (registeredMixedDisplacement step.L r z)) a b ca cb else 0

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

/-- Actual ordinary Input: ell raw U; M_f copied Ubar; N_s/M_n and
ell' fixed W. Re-evaluate only ell and raw group slots when varying U.
No numerical ell/M/N matrix is an external argument. -/
def registeredOrdinaryInput (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U Ubar:Config n)(W:Config m)(Q:RegisteredBond m→SU2)(R:ℕ):
    Input (n:=n)(m:=m)(F:=RegisteredFace n)(B:=RegisteredBond m)
      (C:=RegisteredFace m)(K:=RegisteredComplement m) where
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
  cd:=c.cdfine
  bf:=v.bf
  t:=v.t
  κ:=step.κ
  cdc:=c.cdout
  bc:=v.bc
  tc:=v.tc
  rsel:=v.rsel
  df:=registeredFaceDistance
  dc:=registeredFaceDistance
  ell:=fun a b=>actualCanonicalGaugeCoefficient
    (restrictActualRealMomentum (actualEllSymbol S c.σfine c.cdfine c.fineRoot))
      U R a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2
  ellc:=registeredOutEll S step c W (R/step.L)
  M:=fun a b=>match a with
    | .inl f=>registeredOrdinaryMf S step c Ubar R f.1.1 b.1.1
        (registeredDoubledFace f.1.2 f.2.1) (registeredDoubledFace b.1.2 b.2.1) f.2.2 b.2.2
    | .inr q=>registeredMn S step c W (R/step.L) q b
  N:=registeredN S step c W (R/step.L)

variable (N M:ℕ+)

def registeredHardParity (x:Paper.Lattice (N*2)):HardResidue:=
  fun i=>⟨((x i).val+2*N.val-1)%2,Nat.mod_lt _ (by decide)⟩

/-- Actual first physical fine row in the true hard-mid root chart. -/
def registeredFirstMf
    (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (Ubar:Config (N*2).val)(R:ℕ)(x:Site (N*2).val)(y:Site M.val)
    (a b:HistDoubledTwo)(ca cb:Fin 3):ℝ:=by
  classical
  exact ∑u:Fin 4→Fin(2*R+1),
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
  exact ∑u:Fin 4→Fin(2*R+1),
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
    Input (n:=(N*2).val)(m:=M.val)(F:=RegisteredFace (N*2).val)(B:=RegisteredBond M.val)
      (C:=RegisteredFace M.val)(K:=RegisteredFirstComplement N M) where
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
