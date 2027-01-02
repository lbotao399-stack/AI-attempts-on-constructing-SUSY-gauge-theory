import Step05ActualFirstSignedRawStrongSeedWitness432
import ActualOldOrdinarySignedNativeFieldCore432
import ActualOldSignedPhysicalOrientedAnchor432
import ActualOldNativeParentPathLipschitz432

/-! Exact same physical soft noise bond inverse, native stored
bijection and true oriented incident endpoint. Source candidate. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairPathCompatibility851
noncomputable section
variable (N M:ℕ+)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualFirstSignedChannel432
local notation "RB"=>RegisteredBond M.val

def actualFirstSignedNoiseNativeEquiv432 (cutOut:Paper.Lattice M)(h:H):Equiv.Perm RB where
  toFun:=actualOldOrdinarySignedNativeStored432 cutOut h
  invFun:=actualOldOrdinarySignedNativeStoredInv432 cutOut h
  left_inv:=actualOldOrdinarySignedNativeStoredInv_left432 cutOut h
  right_inv:=actualOldOrdinarySignedNativeStoredInv_right432 cutOut h

theorem actualFirstSignedNoiseStoredRead432 (cutOut:Paper.Lattice M)(h:H)
    (V:Config M.val)(b:RB):
    actualOldOrdinarySignedNativeField432 M cutOut V h b=
      if h.2 b.2 then V (actualOldOrdinarySignedNativeStored432 cutOut h b)
      else (V (actualOldOrdinarySignedNativeStored432 cutOut h b))⁻¹:=by
  let e:=HeldHaar.ownerSourceMulEquiv
  let b0:=actualOldOrdinarySignedNativeStored432 cutOut h b
  unfold actualOldOrdinarySignedNativeField432 sourceConfig actualFirstSignedMidPullFieldAt432
  by_cases hi:h.2 b.2
  · simp only [hi,if_true]
    change e (HeldHaar.ownerLink (V b0))=V b0
    exact e.right_inv _
  · simp only [hi,if_false]
    change e ((HeldHaar.ownerLink (V b0))⁻¹)=(V b0)⁻¹
    rw [e.map_inv,e.right_inv]

/-- Signed oriented physical start, not necessarily stored positive
base, belongs to that stored positive bond's actual two endpoints. -/
theorem actualFirstSignedNoiseAnchorIncident432(cutOut:Paper.Lattice M)(h:H)(b:RB):
    let b0:=actualFirstSignedNoiseNativeEquiv432 M cutOut h b
    actualOldSignedCoarseAnchor432 cutOut h b.1∈
      ({toNativeSite b0.1,toNativeSite (advance b0.1 b0.2)}:Finset (NativeSite M.val)):=by
  classical
  dsimp only
  let y:=actualOldSignedNativeOrientedStart432 cutOut h b.1
  let b0:=actualFirstSignedNoiseNativeEquiv432 M cutOut h b
  change toNativeSite y∈({toNativeSite b0.1,toNativeSite (advance b0.1 b0.2)}:Finset (NativeSite M.val))
  have hbase:=actualOldSignedNativeStoredStart432 cutOut h b
  have haxis:b0.2=h.1 b.2:=rfl
  by_cases hi:h.2 b.2
  · have h0:b0.1=y:=by simpa [hi] using hbase
    simp [h0]
  · have h0:siteEquiv M cutOut b0.1=siteEquiv M cutOut y-Paper.unitStep (h.1 b.2):=by
      simpa [hi,b0,actualFirstSignedNoiseNativeEquiv432] using congrArg (siteEquiv M cutOut) hbase
    have he:advance b0.1 b0.2=y:=by
      apply (siteEquiv M cutOut).injective
      rw [advance_equal,h0,haxis]
      abel
    simp [he]


/-- The actual native positive step has a literal coordinate
lift of length one, including at the periodic seam. -/
theorem actualFirstNativeAdvanceDistance432 {m:ℕ}[NeZero m]
    (x:Site m)(i:Fin 4):
    letI : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
    dist (toNativeSite x) (toNativeSite (advance x i))≤1:=by
  dsimp only
  change (nativeSupDist (toNativeSite x) (toNativeSite (advance x i)):ℝ)≤1
  have h:nativeSupDist (toNativeSite x) (toNativeSite (advance x i))≤1:=by
    apply Nat.find_min' (existsRadius _ _)
    refine ⟨fun j=>if i=j then 1 else 0,?_,?_⟩
    · funext j
      unfold torusShift
      change actualOldNativeCoord432 x j+((if i=j then 1 else 0:ℤ):ZMod m)=
        actualOldNativeCoord432 (advance x i) j
      rw [actualOldNativeCoordAdvance432]
      split <;> simp_all
    · intro j
      by_cases h:i=j <;> norm_num [h]
  exact_mod_cast h

variable (L:ℕ)(cutFine:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
variable (cutOut:Paper.Lattice M)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {C K:Type}[Fintype C][Fintype K][DecidableEq C]
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=RegisteredFace(N*2).val)
  (B:=RB)(C:=C)(K:=K))
local notation "idH"=>actualFirstIdentityChannel432
include L cutFine cutN in
theorem actualFirstSignedNoiseChord432(h:H)(b:RB)
    (hB:∀h b,(X h).bond b=b)
    (hV:(X h).V=actualOldOrdinarySignedNativeField432 M cutOut (X idH).V h)
    (hQ:(X h).Q b=if h.2 b.2 then (X idH).Q (actualOldOrdinarySignedNativeStored432 cutOut h b)
      else ((X idH).Q (actualOldOrdinarySignedNativeStored432 cutOut h b))⁻¹):
    chord ((X h).noiseGroup b)=
      chord ((X idH).noiseGroup (actualOldOrdinarySignedNativeStored432 cutOut h b)):=by
  let b0:=actualOldOrdinarySignedNativeStored432 cutOut h b
  let V:=(X idH).V b0
  let Q:=(X idH).Q b0
  unfold Input.noiseGroup
  rw [hB,hB,hV,actualFirstSignedNoiseStoredRead432,hQ]
  by_cases hi:h.2 b.2
  · simp [hi]
  · simp only [hi,if_false,inv_inv]
    change chord (V⁻¹*Q)=chord (V*Q⁻¹)
    rw [show V⁻¹*Q=V⁻¹*(V*Q⁻¹)⁻¹*(V⁻¹)⁻¹ by group,chordConj,chordInv]

end
end Step17Source.Occupied.HardTwo
