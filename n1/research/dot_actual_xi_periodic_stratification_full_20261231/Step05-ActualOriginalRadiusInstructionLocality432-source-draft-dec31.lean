import Step05ActualOriginalCubes432
import Step05ActualOriginalCenterInstructionLocality432

/-! Locality of actual original radius recursion, retaining each
earlier-center candidate and every failed endpoint trial. Inputs
are true color/aux record equality in one actual potential window.
No independently sampled ξ or derivative of Borel decisions. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851 ActualNativeH2OwnerJoin851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

theorem actualEarlierRadiusLocal432 (r:ℕ)(centers centers':Finset (Site n))
    (cc cc':Site n→ℕ)(x:Site n)
    (hc:∀y,nativeSupDist x y≤r→cc y=cc' y)
    (hC:∀y,nativeSupDist x y≤r→(y∈centers↔y∈centers')):
    actualRadiusEarlier432 r centers cc x=actualRadiusEarlier432 r centers' cc' x:=by
  classical
  ext y
  by_cases hy:nativeSupDist x y≤r
  · have hx:=hc x (by simp [actualSupDistSelfZero432])
    simp [actualRadiusEarlier432,hy,hc y hy,hx,hC y hy]
  · simp [actualRadiusEarlier432,hy]

theorem actualRadiusAllowedLocal432 (r H C0:ℕ)(centers centers':Finset (Site n))
    (cc cc':Site n→ℕ)(R R':Site n→ℕ)(x:Site n)
    (hEarlier:actualRadiusEarlier432 r centers cc x=actualRadiusEarlier432 r centers' cc' x)
    (hR:∀y,nativeSupDist x y≤r→R y=R' y)(m:ℕ):
    actualRadiusAllowed432 r H C0 centers cc R x m↔
      actualRadiusAllowed432 r H C0 centers' cc' R' x m:=by
  classical
  have hRoster:actualRadiusTestRoster432 r centers cc x=
      actualRadiusTestRoster432 r centers' cc' x:=by
    unfold actualRadiusTestRoster432
    rw [hEarlier]
  have hBad:∀q∈actualRadiusTestRoster432 r centers' cc' x,
      actualBadEndpoint432 H C0 R x q m↔actualBadEndpoint432 H C0 R' x q m:=by
    intro q hq
    have hy:nativeSupDist x q.1≤r:=
      (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2.2
    unfold actualBadEndpoint432
    rw [hR q.1 hy]
  unfold actualRadiusAllowed432
  rw [hRoster]
  constructor
  · intro h q hq hb
    exact h q hq ((hBad q hq).mpr hb)
  · intro h q hq hb
    exact h q hq ((hBad q hq).mp hb)

theorem actualFirstRadiusTrialLocal432 (r H C0 B:ℕ)(centers centers':Finset (Site n))
    (cc cc':Site n→ℕ)(R R':Site n→ℕ)(x:Site n)
    (hEarlier:actualRadiusEarlier432 r centers cc x=actualRadiusEarlier432 r centers' cc' x)
    (hR:∀y,nativeSupDist x y≤r→R y=R' y):
    actualFirstRadiusTrial432 r H C0 B centers cc R x=
      actualFirstRadiusTrial432 r H C0 B centers' cc' R' x:=by
  classical
  have hGood:(Finset.range (16*B+1)).filter
      (actualRadiusAllowed432 r H C0 centers cc R x)=
    (Finset.range (16*B+1)).filter
      (actualRadiusAllowed432 r H C0 centers' cc' R' x):=by
    ext m
    simp only [Finset.mem_filter]
    rw [actualRadiusAllowedLocal432 r H C0 centers centers' cc cc' R R' x hEarlier hR m]
  unfold actualFirstRadiusTrial432
  rw [hGood]

/-- At step k, all original radius reads are contained in a
genuine k*r ball (plus center-record footprint below). -/
theorem actualRadiusHistoryLocal432 (r H C0 B:ℕ)(centers centers':Finset (Site n))
    (cc cc':Site n→ℕ):
    ∀k x,(∀y,nativeSupDist x y≤k*r→cc y=cc' y)→
      (∀y,nativeSupDist x y≤k*r→(y∈centers↔y∈centers'))→
      actualRadiusHistory432 r H C0 B centers cc k x=
        actualRadiusHistory432 r H C0 B centers' cc' k x:=by
  classical
  intro k
  induction k with
  | zero =>simp [actualRadiusHistory432]
  | succ k ih =>
    intro x hc hC
    have hx:=hc x (by simp [actualSupDistSelfZero432])
    have hxc:=hC x (by simp [actualSupDistSelfZero432])
    have hPrev:∀y,nativeSupDist x y≤r→
        actualRadiusHistory432 r H C0 B centers cc k y=
          actualRadiusHistory432 r H C0 B centers' cc' k y:=by
      intro y hy
      apply ih y
      · intro z hz
        apply hc z
        exact (nativeSupTriangle x y z).trans (by rw [Nat.succ_mul];omega)
      · intro z hz
        apply hC z
        exact (nativeSupTriangle x y z).trans (by rw [Nat.succ_mul];omega)
    have hEarlier:=actualEarlierRadiusLocal432 r centers centers' cc cc' x
      (fun y hy=>hc y (by rw [Nat.succ_mul];omega))
      (fun y hy=>hC y (by rw [Nat.succ_mul];omega))
    have hTrial:=actualFirstRadiusTrialLocal432 r H C0 B centers centers' cc cc'
      (actualRadiusHistory432 r H C0 B centers cc k)
      (actualRadiusHistory432 r H C0 B centers' cc' k) x hEarlier hPrev
    by_cases hSel:x∈centers∧cc x=k
    · have hSel':x∈centers'∧cc' x=k:=⟨hxc.mp hSel.1, hx.symm.trans hSel.2⟩
      rw [actualRadiusHistory432,actualRadiusHistory432,if_pos hSel,if_pos hSel',hTrial]
    · have hSel':¬(x∈centers'∧cc' x=k):=fun hh=>hSel ⟨hxc.mpr hh.1,hx.trans hh.2⟩
      rw [actualRadiusHistory432,actualRadiusHistory432,if_neg hSel,if_neg hSel']
      exact hPrev x (by simp [actualSupDistSelfZero432])

/-- Complete original literal record roster on radius K*(1000H+H)
pays both radius recursion and greedy center membership. One
physical instruction draw, all candidate tests included. -/
def actualRadiusCompleteRecordWindow432 (H:ℕ):ℕ:=
  Fintype.card (ActualOriginalCubeColors432 H)*(1000*H+H)

theorem actualOriginalRadiusPhysicalRosterLocal432 (H C0:ℕ)
    (a a':DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (x:Site n)
    (hC:∀q∈actualCenterColorReadRoster432 (1000*H)
      (actualRadiusCompleteRecordWindow432 H) x,
        actualCenterColorReadValue432 (1000*H) a q=actualCenterColorReadValue432 (1000*H) a' q)
    (hA:∀q∈actualCenterAuxReadRoster432 (1000*H)
      (actualRadiusCompleteRecordWindow432 H) x,
        actualCenterAuxReadValue432 (1000*H) a q=actualCenterAuxReadValue432 (1000*H) a' q):
    actualOriginalRadius432 H C0 a x=actualOriginalRadius432 H C0 a' x:=by
  classical
  let K:=Fintype.card (ActualOriginalCubeColors432 H)
  let D:=actualRadiusCompleteRecordWindow432 H
  have hcolor:∀y,nativeSupDist x y≤D→
      actualOriginalTorusColor432 (1000*H) a y=
        actualOriginalTorusColor432 (1000*H) a' y:=by
    intro y hy
    have hY:=distInBall D x y hy
    unfold actualOriginalTorusColor432
    congr 1
    apply actualOriginalColorOfCompleteRead432
    · intro v z;exact hC (y,v,z) (Finset.mem_product.mpr ⟨hY,Finset.mem_univ _⟩)
    · intro w;exact hA (y,w) (Finset.mem_product.mpr ⟨hY,Finset.mem_univ _⟩)
  unfold actualOriginalRadius432
  apply actualRadiusHistoryLocal432
  · intro y hy
    apply hcolor y
    change nativeSupDist x y≤K*(1000*H+H)
    rw [Nat.mul_add]
    omega
  · intro y hy
    unfold actualOriginalCenters432
    apply actualGreedyCenterLocal432
    intro z hz
    apply hcolor z
    exact (nativeSupTriangle x y z).trans (by
      change _≤K*(1000*H+H)
      rw [Nat.mul_add]
      omega)

#print axioms actualRadiusHistoryLocal432
#print axioms actualOriginalRadiusPhysicalRosterLocal432
end
end XuGap.ActualRepairInstructionOrbit851
