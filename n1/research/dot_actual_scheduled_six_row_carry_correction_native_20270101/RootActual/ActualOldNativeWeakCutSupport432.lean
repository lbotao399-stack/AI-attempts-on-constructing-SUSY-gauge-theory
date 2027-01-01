import ActualOldNativeWeakPhysicalGeometry432
import ActualOldNativeRegisteredMfMatrixMajorant432

/-! Exact true physical nonzero-cut support and local weak-ball
receiver for the selected row. Both actual coarse and fine
parent weak balls use output-lattice radius, before-L no
fictitious R fine-unit inflation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
local notation "K" => RegisteredComplement M.val
variable (step:ActualOrdinaryHistoryStep)
local notation "mp(" x "," z ")" =>canonicalRoute (registeredMixedDisplacement step.L
  (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)

def actualOldFineParentWeakSet432(L:ℕ)(q:NativeSite M.val)(D:ℕ):Finset (Link N.val):=
  Finset.univ.filter fun e=>nativeSupDist q (nativeCenteredParent L e.1)≤D

def actualOldCoarseWeakSet432(q:NativeSite M.val)(D:ℕ):Finset (Link M.val):=
  Finset.univ.filter fun e=>nativeSupDist q (toNativeSite e.1)≤D

theorem actualOldNativeWeakMixedHitRadius432(x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)
    (z:LiftVector)(R:ℕ)(hHit:registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y)
    (hLen:(mp(x,z)).length≤R):
    nativeSupDist (nativeCenteredParent (m:=M.val) step.L x) (toNativeSite y)≤R/step.L+1:=by
  let rr:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨z,funext hHit,fun i=>?_⟩
  have hn:((registeredMixedDisplacement step.L rr z) i).natAbs≤R:=by
    apply (Finset.single_le_sum (f:=fun j:Fin 4=>((registeredMixedDisplacement step.L rr z) j).natAbs)
      (fun j _=>Nat.zero_le _) (Finset.mem_univ i)).trans
    simpa [canonicalRoute_length,rr] using hLen
  have hr:(rr i).natAbs≤step.L/2:=by
    unfold rr actualCenteredMidResidue
    have h:=(registeredResidue step.L step.hL x i).isLt
    omega
  have hL:0<step.L:=step.hL
  have hzi:step.L*(z i).natAbs≤R+step.L/2:=by
    have hh:=Int.natAbs_add_le ((step.L:ℤ)*z i-rr i) (rr i)
    rw [sub_add_cancel,Int.natAbs_mul,Int.natAbs_natCast] at hh
    exact hh.trans (Nat.add_le_add hn hr)
  have hbound:(z i).natAbs≤R/step.L+1:=by
    have hh:=Nat.mod_add_div R step.L
    have hm:=Nat.mod_lt R hL
    by_contra! h
    have hmul:=Nat.mul_le_mul_left step.L (show R/step.L+2≤(z i).natAbs by omega)
    rw [Nat.mul_add] at hmul
    omega
  rw [←Int.natCast_natAbs]
  exact_mod_cast hbound

theorem actualOldNativeWeakSameCutSupport432 {n:ℕ}[NeZero n]{A0 B0:Type}
    (T0:FlatSymbol A0 B0)(U:Config n)(R:ℕ)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n)
    (a:A0)(b:B0)(ca cb:Fin 3)
    (h:actualCanonicalGaugeCoefficient T0 U R x y a b ca cb≠0):
    nativeSupDist (toNativeSite x) (toNativeSite y)≤R:=by
  classical
  unfold actualCanonicalGaugeCoefficient at h
  have hE:∃u:Fin 4→Fin (2*R+1), (canonicalRoute (boundedLiftVector R u)).length≤R∧endSigned x (canonicalRoute (boundedLiftVector R u))=y:=by
    by_contra! hNo
    apply h
    apply Finset.sum_eq_zero
    intro u _
    have hh:¬((canonicalRoute (boundedLiftVector R u)).length≤R∧endSigned x (canonicalRoute (boundedLiftVector R u))=y):=by
      intro he;exact (hNo u he.1) he.2
    simp [hh]
  obtain ⟨u,hGood⟩:=hE
  let z:=boundedLiftVector R u
  rw [←hGood.2]
  exact (actualOldNativeWeakEndpointRadius432 x (canonicalRoute z)).trans hGood.1

theorem actualOldNativeWeakMixedCutSupport432
    (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(Ubar:Config N.val)(R:ℕ)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(a b:HistDoubledTwo)(ca cb:Fin 3)
    (h:registeredOrdinaryMf S step row Ubar R x y a b ca cb≠0):
    nativeSupDist (nativeCenteredParent (m:=M.val) step.L x) (toNativeSite y)≤R/step.L+1:=by
  classical
  unfold registeredOrdinaryMf actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient at h
  have hE:∃u:Fin 4→Fin (2*R+1), registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) (boundedLiftVector R u) y∧
      (mp(x,boundedLiftVector R u)).length≤R:=by
    by_contra! hNo
    apply h
    apply Finset.sum_eq_zero
    intro u _
    by_cases hh:registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) (boundedLiftVector R u) y
    · have hb:¬(mp(x,boundedLiftVector R u)).length≤R:=Nat.not_le_of_lt (hNo u hh)
      simp [hh,hb]
    · simp [hh]
  obtain ⟨u,hGood⟩:=hE
  let z:=boundedLiftVector R u
  exact actualOldNativeWeakMixedHitRadius432 step x y z R hGood.1 hGood.2

theorem actualOldNativeWeakFinePathInside432(hNM:N.val=step.L*M.val)
    (q:NativeSite M.val)(D D0 R:ℕ)(x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(p:List Step)
    (hstart:nativeSupDist q (nativeCenteredParent step.L x)≤D0)
    (hp:p.length≤R)(hD:D0+R/step.L+1≤D)(e:Link N.val)(he:e∈actualRouteReads x p):
    e∈actualOldFineParentWeakSet432 (N:=N) step.L q D:=by
  simp only [actualOldFineParentWeakSet432,Finset.mem_filter,Finset.mem_univ,true_and]
  calc
    _≤nativeSupDist q (nativeCenteredParent step.L x)+
      nativeSupDist (nativeCenteredParent step.L x) (nativeCenteredParent step.L e.1):=
      actualOldNativeWeakSupTriangle432 _ _ _
    _≤D0+(R/step.L+1):=add_le_add hstart
        (actualOldNativeWeakCenteredParentDist432 step hNM R x e.1 ((actualOldNativeWeakReadRadius432 x p e he).trans hp))
    _≤D:=by omega

theorem actualOldNativeWeakCoarsePathInside432(q:NativeSite M.val)(D D0 R:ℕ)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(p:List Step)
    (hstart:nativeSupDist q (toNativeSite x)≤D0)
    (hp:p.length≤R)(hD:D0+R≤D)(e:Link M.val)(he:e∈actualRouteReads x p):
    e∈actualOldCoarseWeakSet432 q D:=by
  simp only [actualOldCoarseWeakSet432,Finset.mem_filter,Finset.mem_univ,true_and]
  calc
    _≤nativeSupDist q (toNativeSite x)+nativeSupDist (toNativeSite x) (toNativeSite e.1):=
      actualOldNativeWeakSupTriangle432 _ _ _
    _≤D0+R:=add_le_add hstart ((actualOldNativeWeakReadRadius432 x p e he).trans hp)
    _≤D:=hD


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakMixedCutSupport432
#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakFinePathInside432
