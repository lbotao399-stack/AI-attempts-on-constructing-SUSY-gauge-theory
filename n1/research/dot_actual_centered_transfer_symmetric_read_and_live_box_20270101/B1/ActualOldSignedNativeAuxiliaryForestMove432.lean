import ActualOldNativeCenteredForest432
import ActualOldSignedRawFineCenterPairGeometry432
import ActualOldRawLikelihoodSignedTagMove432

/-! Actual original centered axial-order slice forest. The
slice order tag is transported by the same physical signed
axis permutation, independently of the repair instruction.
Literal odd centered root and route, no fixed natural order
under a permutation. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
  (hodd:2*((L-1)/2)=L-1)
  (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
local notation "A"=>actualOldSignedNativeOrientedStart432 cutF h
local notation "B"=>actualOldSignedNativeOrientedStart432 cutC h

theorem actualOldSignedTreePhysicalParent432(x:Site N.val):
    physicalParent L (A x)=B (physicalParent L x):=by
  apply actualOldNativeSiteInjective432 (M:=M)
  rw [actualOldNativeSignedCoordRead432]
  simpa [physicalParent,fromNativeSiteCoord] using
    actualOldSignedNativeCenteredParent432 L hL hNM hodd cutF h x

theorem actualOldSignedTreeRoot432(x:Site N.val):
    A (actualOldNativeCenteredRoot432 L hL hNM x)=
       actualOldNativeCenteredRoot432 L hL hNM (A x):=by
  unfold actualOldNativeCenteredRoot432
  rw [actualOldSignedNativeFineCenterMove432 L hL hNM cutF cutC h,
    actualOldSignedTreePhysicalParent432 L hL hNM hodd cutF cutC h]

/-- Representatives of the centered digit in its true interval
are unique modulo the whole fine period. This remains true
at the periodic seam, since L≤N. -/
theorem actualOldSignedTreeOffsetBound432(x:Site N.val)(i:Fin 4):
    -(((L-1)/2:ℕ):ℤ)≤actualOldNativeCenteredOffset432 L x i∧
      actualOldNativeCenteredOffset432 L x i≤(((L-1)/2:ℕ):ℤ):=by
  unfold actualOldNativeCenteredOffset432
  have hr:=Nat.mod_lt ((coord x i).val+(L-1)/2) hL
  omega

theorem actualOldSignedTreeOffset432(x:Site N.val):
    actualOldNativeCenteredOffset432 L (A x)=
      actualStationaryHLift h (actualOldNativeCenteredOffset432 L x):=by
  funext j
  obtain ⟨i,rfl⟩:=h.1.surjective j
  have e0:=actualOldNativeRootOffset432 L hL hNM x i
  have e1:=actualOldNativeRootOffset432 L hL hNM (A x) (h.1 i)
  have hx:=actualOldSignedOrientedCoord432 cutF h x i
  have hr:=actualOldSignedOrientedCoord432 cutF h
    (actualOldNativeCenteredRoot432 L hL hNM x) i
  rw [actualOldSignedTreeRoot432 L hL hNM hodd cutF cutC h] at hr
  change actualOldNativeCoord432 (A x) (h.1 i)=_ at hx
  change actualOldNativeCoord432 (actualOldNativeCenteredRoot432 L hL hNM (A x)) (h.1 i)=_ at hr
  let c:ℤ:=((L-1)/2:ℕ)
  let a:=actualOldNativeCenteredOffset432 L (A x) (h.1 i)
  let b:=actualOldNativeCenteredOffset432 L x i
  have ha:=actualOldSignedTreeOffsetBound432 L hL hodd (A x) (h.1 i)
  have hb:=actualOldSignedTreeOffsetBound432 L hL hodd x i
  have hc:2*c<(N.val:ℤ):=by
    have hm:M.val≥1:=M.pos
    have hN:N.val≥L:=by rw [hNM]; nlinarith
    dsimp [c]
    omega
  have uniq (d:ℤ)(hd:-c≤d∧d≤c)(he:(a:ZMod N.val)=(d:ZMod N.val)):
      a=d:=by
    obtain ⟨k,hk⟩: (N.val:ℤ)∣a-d:=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    have ha':-c≤a∧a≤c:=ha
    have hk0:k=0:=by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hn|hn
      · have hkn:k≤-1:=by omega
        nlinarith [mul_le_mul_of_nonneg_left hkn
          (show 0≤(N.val:ℤ) by positivity)]
      · have hkn:1≤k:=by omega
        nlinarith [mul_le_mul_of_nonneg_left hkn
          (show 0≤(N.val:ℤ) by positivity)]
    omega
  by_cases hs:h.2 i
  · simp only [hs,if_true] at hx hr
    have he:(a:ZMod N.val)=(b:ZMod N.val):=by
      rw [hr,hx] at e1
      dsimp [a,b] at *
      linear_combination e1-e0
    simpa [actualStationaryHLift,hs,a,b] using uniq b hb he
  · simp only [hs,if_false] at hx hr
    have he:(a:ZMod N.val)=((-b):ZMod N.val):=by
      rw [hr,hx] at e1
      dsimp [a,b] at *
      push_cast
      linear_combination e1+e0
    have hbn:-c≤-b∧-b≤c:=by
      change -c≤b∧b≤c at hb
      omega
    simpa [actualStationaryHLift,hs,a,b] using uniq (-b) hbn he

def actualOldSignedTreeTagEquiv432:(Site M.val→FrameOrder)≃(Site M.val→FrameOrder):=
  actualOldRawTagArrayEquiv432 (actualOldSignedNativeOrientedStartEquiv432 cutC h)
    (fun _=>actualOldSignedFrameOrderEquiv432 h)

theorem actualOldSignedTreeTagAt432(tag:Site M.val→FrameOrder)(y:Site M.val):
    actualOldSignedTreeTagEquiv432 cutC h tag (B y)=
      actualOldSignedFrameOrderEquiv432 h (tag y):=by
  simp [actualOldSignedTreeTagEquiv432,actualOldRawTagArrayEquiv432]

theorem actualOldSignedTreeRoute432(tag:Site M.val→FrameOrder)(x:Site N.val):
    (actualOldNativeTreeRoute432 L tag x).map (actualOldSignedPhysicalStep432 h)=
      actualOldNativeTreeRoute432 L (actualOldSignedTreeTagEquiv432 cutC h tag) (A x):=by
  unfold actualOldNativeTreeRoute432
  rw [actualOldSignedOrderedLiftRouteMove432,
    actualOldSignedTreePhysicalParent432 L hL hNM hodd cutF cutC h,
    actualOldSignedTreeTagAt432,
    actualOldSignedTreeOffset432 L hL hNM hodd cutF cutC h]

/-- Same actual raw/repaired root transport at the same sampled
slice tree. The transformed order tag is used once; the two
repair fields need not be equal. -/
theorem actualOldSignedTreeUndoFrame432(tag:Site M.val→FrameOrder)(U:Config N.val)(x:Site N.val):
    actualAuxiliaryUndoFrame (actualOldOrdinarySignedNativeField432 N cutF U h)
      (actualOldNativeAuxiliaryForest432 L hL hNM tag) x=
    actualAuxiliaryUndoFrame U
      (actualOldNativeAuxiliaryForest432 L hL hNM (actualOldSignedTreeTagEquiv432 cutC h tag)) (A x):=by
  unfold actualAuxiliaryUndoFrame actualOldNativeAuxiliaryForest432
  rw [actualOldSignedNativeRawTransport432,
    actualOldSignedTreeRoot432 L hL hNM hodd cutF cutC h,
    actualOldSignedTreeRoute432 L hL hNM hodd cutF cutC h]

end
end Step17Source.Occupied.Marked
