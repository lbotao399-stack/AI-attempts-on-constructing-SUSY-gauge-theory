import ActualOldRegisteredSixEnergyStructuralReads432
import ActualFirstGroupedEnergyRowBirth432
import ActualFirstSignedPhysicalStoredRead432

/-! Literal first RAW/MID/C output six-row read dispatcher.
Old same-level primitives are reused; mixed Mf and MID Nh use
the actual hard two-child doubled lift and distinct raw anchors.
No numerical nonzero test or shortest path. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualRepairPathCompatibility851
open scoped BigOperators
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "P" => ActualOldRawEnergyReadPacket432 (N*2).val M.val
variable (step:ActualOrdinaryHistoryStep)(cutFine:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
variable (R:ℕ)
local notation "Rout" => R/(2*step.L)
local infixl:65 " ∪ᵣ " => actualOldReadUnion432

def actualFirstMfMid432 (x:Site (N*2).val):Site N.val:=
  (siteEquiv N cutN).symm (hardMidParent N (siteEquiv (N*2) cutFine x))
def actualFirstMfLift432(x:Site (N*2).val)(z:LiftVector):LiftVector:=
  let mid:=actualFirstMfMid432 N cutFine cutN x
  let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL mid)
  let e:=registeredHardParity N (siteEquiv (N*2) cutFine x)
  fun i=>2*registeredMixedDisplacement step.L r z i-((e i).val:ℤ)
def actualFirstMfPossible432(x:Site (N*2).val)(y:Site M.val):Prop:=
  ∃u:Fin 4→Fin(2*R+1),
    let z:=boundedLiftVector R u
    registeredCellHit (nativeCenteredParent step.L (actualFirstMfMid432 N cutFine cutN x)) z y∧
      (canonicalRoute (actualFirstMfLift432 N step cutFine cutN x z)).length≤R
def actualFirstMfReads432(x:Site (N*2).val)(y:Site M.val):Finset (Link (N*2).val):=by
  classical
  exact Finset.univ.biUnion (fun u:Fin 4→Fin(2*R+1)=>
    let z:=boundedLiftVector R u
    let p:=canonicalRoute (actualFirstMfLift432 N step cutFine cutN x z)
    if registeredCellHit (nativeCenteredParent step.L (actualFirstMfMid432 N cutFine cutN x)) z y∧
      p.length≤R then (actualRouteReads x p).toFinset else ∅)

def actualFirstNhRawAnchor432(x:Site N.val):Site (N*2).val:=
  (siteEquiv (N*2) cutFine).symm (Paper.fineSite (siteEquiv N cutN x))
def actualFirstNhLift432(x:Site N.val)(z:LiftVector):LiftVector:=
  let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
  fun i=>2*registeredMixedDisplacement step.L r z i
def actualFirstNhPossible432(x:Site N.val)(y:Site M.val):Prop:=
  ∃u:Fin 4→Fin(2*R+1),
    let z:=boundedLiftVector R u
    registeredCellHit (nativeCenteredParent step.L x) z y∧
      (canonicalRoute (actualFirstNhLift432 N step x z)).length≤R
def actualFirstNhReads432(x:Site N.val)(y:Site M.val):Finset(Link (N*2).val):=by
  classical
  exact Finset.univ.biUnion (fun u:Fin 4→Fin(2*R+1)=>
    let z:=boundedLiftVector R u
    let p:=canonicalRoute (actualFirstNhLift432 N step x z)
    if registeredCellHit (nativeCenteredParent step.L x) z y∧p.length≤R
      then (actualRouteReads (actualFirstNhRawAnchor432 N cutFine cutN x) p).toFinset else ∅)

/-- Exact read agreement for the literal first mixed kernel.
All original finite displacement labels survive including
the zero-length route with no group-product read. -/
theorem actualFirstMfReadsEq432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
    (U V:Config (N*2).val)(x:Site (N*2).val)(y:Site M.val)
    (a b:HistDoubledTwo)(ca cb:Fin 3)
    (h:∀e∈actualFirstMfReads432 N M step cutFine cutN R x y,U e=V e):
    registeredFirstMf N M hard soft step cutFine cutN U R x y a b ca cb=
      registeredFirstMf N M hard soft step cutFine cutN V R x y a b ca cb:=by
  classical
  unfold registeredFirstMf
  apply Finset.sum_congr rfl
  intro u _
  dsimp
  split
  · rename_i hhit
    unfold actualFirstMfPhysicalPath actualPrescribedGaugePathCoefficient
    split
    · rename_i hcut
      congr 1
      apply gaugeTransportEntryActualReads
      intro e he
      apply h e
      unfold actualFirstMfReads432
      apply Finset.mem_biUnion.mpr
      refine ⟨u,Finset.mem_univ _,?_⟩
      simpa [actualFirstMfLift432,actualFirstMfMid432,hhit,hcut] using he
    · rfl
  · rfl

theorem actualFirstNhReadsEq432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
    (U V:Config (N*2).val)(x:Site N.val)(y:Site M.val)
    (a:HistComplement)(b:HistDoubledTwo)(ca cb:Fin 3)
    (h:∀e∈actualFirstNhReads432 N M step cutFine cutN R x y,U e=V e):
    registeredFirstNh N M hard soft step cutFine cutN U R x y a b ca cb=
      registeredFirstNh N M hard soft step cutFine cutN V R x y a b ca cb:=by
  classical
  unfold registeredFirstNh
  apply Finset.sum_congr rfl
  intro u _
  dsimp
  split
  · rename_i hhit
    unfold actualFirstNhPhysicalPath actualPrescribedGaugePathCoefficient
    split
    · rename_i hcut
      congr 1
      apply gaugeTransportEntryActualReads
      intro e he
      apply h e
      unfold actualFirstNhReads432
      apply Finset.mem_biUnion.mpr
      refine ⟨u,Finset.mem_univ _,?_⟩
      simpa [actualFirstNhLift432,actualFirstNhRawAnchor432,hhit,hcut] using he
    · rfl
  · rfl

def actualFirstMStructural432(a:InputRow F B)(q:CC C):Prop:=
  match a with
  | .inl f=>actualFirstMfPossible432 N M step cutFine cutN R f.1.1 q.1.1
  | .inr b=>actualOldSameLevelPossible432 Rout b.1.1 q.1.1
def actualFirstMReads432(a:InputRow F B)(q:CC C):P:=
  match a with
  | .inl f=>⟨∅,actualFirstMfReads432 N M step cutFine cutN R f.1.1 q.1.1,∅,∅⟩
  | .inr b=>⟨∅,∅,actualOldSameLevelEntryReads432 Rout b.1.1 q.1.1,∅⟩

def actualFirstNStructural432(k:K)(q:CC C):Prop:=
  match k with
  | .inl p=>actualFirstNhPossible432 N M step R p.1 q.1.1
  | .inr p=>actualOldSameLevelPossible432 Rout p.1 q.1.1
def actualFirstNReads432(k:K)(q:CC C):P:=
  match k with
  | .inl p=>⟨∅,actualFirstNhReads432 N M step cutFine cutN R p.1 q.1.1,∅,∅⟩
  | .inr p=>⟨∅,∅,actualOldSameLevelEntryReads432 Rout p.1 q.1.1,∅⟩

variable (t tc rsel:ℝ)
def actualFirstPullReads432(a:InputRow F B):P:=by
  classical exact actualOldReadBiUnion432
    (Finset.univ.filter (actualFirstMStructural432 N M step cutFine cutN R a))
    (fun q=>actualFirstMReads432 N M step cutFine cutN R a q ∪ᵣ
      actualOldCarryRead432 Rout tc rsel q)
def actualFirstComplReads432(k:K):P:=by
  classical exact actualOldReadBiUnion432
    (Finset.univ.filter (actualFirstNStructural432 N M step R k))
    (fun q=>actualFirstNReads432 N M step cutFine cutN R k q ∪ᵣ
      actualOldCarryRead432 Rout tc rsel q)

def actualFirstRawSixEnergyRead432:RawRow F B C K→P
  | .inl p=>actualOldRawFacePacket432 p ∪ᵣ
    ⟨actualOldSelectorTestReads432 t rsel p,∅,∅,∅⟩ ∪ᵣ
    actualOldReadBiUnion432 (Finset.univ:Finset(Fin 2×Fin 3))
      (fun u=>actualOldFineERead432 R (p,u.1,u.2) ∪ᵣ
        actualFirstPullReads432 N M step cutFine cutN R tc rsel (.inl (p,u.1,u.2)))
  | .inr (.inl b)=>actualOldNoisePacket432 b ∪ᵣ
    actualOldReadBiUnion432 (Finset.univ:Finset (Fin 3))
      (fun c=>actualFirstPullReads432 N M step cutFine cutN R tc rsel (.inr (b,c)))
  | .inr (.inr (.inl q))=>actualOldCoarseFacePacket432 q ∪ᵣ
    ⟨∅,∅,actualOldSelectorTestReads432 tc rsel q,∅⟩ ∪ᵣ
    actualOldReadBiUnion432 (Finset.univ:Finset (Fin 2×Fin 3))
      (fun u=>actualOldCoarseERead432 Rout (q,u.1,u.2) ∪ᵣ
        actualOldCarryRead432 Rout tc rsel (q,u.1,u.2))
  | .inr (.inr (.inr (.inl p)))=>by
    classical exact actualOldReadBiUnion432 (Finset.univ:Finset (Fin 2×Fin 3)) (fun u=>
      let q:CC C:=(p,u.1,u.2)
      actualOldCarryRead432 Rout tc rsel q ∪ᵣ actualOldCoarseERead432 Rout q ∪ᵣ
      actualOldReadBiUnion432 (Finset.univ.filter (fun a:InputRow F B=>
        actualFirstMStructural432 N M step cutFine cutN R a q))
        (fun a=>actualFirstMReads432 N M step cutFine cutN R a q ∪ᵣ actualOldEAllRead432 R a))
  | .inr (.inr (.inr (.inr (.inl k))))=>actualFirstComplReads432 N M step cutFine cutN R tc rsel k
  | .inr (.inr (.inr (.inr (.inr p))))=>by
    classical exact actualOldReadBiUnion432 (Finset.univ:Finset (Fin 2×Fin 3)) (fun u=>
      let q:CC C:=(p,u.1,u.2)
      actualOldCarryRead432 Rout tc rsel q ∪ᵣ
      actualOldReadBiUnion432 (Finset.univ.filter (fun a:InputRow F B=>
        actualFirstMStructural432 N M step cutFine cutN R a q))
        (fun a=>actualFirstMReads432 N M step cutFine cutN R a q ∪ᵣ
          actualFirstPullReads432 N M step cutFine cutN R tc rsel a) ∪ᵣ
      actualOldReadBiUnion432 (Finset.univ.filter (fun k:K=>actualFirstNStructural432 N M step R k q))
        (fun k=>actualFirstNReads432 N M step cutFine cutN R k q ∪ᵣ
          actualFirstComplReads432 N M step cutFine cutN R tc rsel k))

end Step17Source.Occupied.Marked
