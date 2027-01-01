import ActualOldNativeMandatoryProfileAnchorDiameter432
/-! Exact actual complete mandatory bank physical anchor diameters:
raw/selected affine energy has the literal singleton anchor;
determinant and likelihood use both true stored endpoints;
all five original profile kinds use their true incidence anchors.
No arbitrary diameter premise for this complete bank. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.NativeSchwartz XuGap.ActualSelectedEnergyRoster851 XuGap.ActualGeneratedMandatorySplit851
 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualFiniteSU2OverlapU01
 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCanonicalLiftPath851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]
local instance b1MandatoryAllMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
theorem actualOldNativeMandatoryLikelihoodRootDist432
    (e:ActualOldNativeReverseLikelihoodKey432 m)(x:NativeSite m)
    (hx:x∈actualOldNativeReverseLikelihoodAnchors432 e):
    dist e.1 x≤1:=by
  classical
  rcases e with ⟨q,μ⟩
  cases μ with
  | none=>
    have he:x=q:=by simpa [actualOldNativeReverseLikelihoodAnchors432] using hx
    subst x
    simp
  | some j=>
    simp only [actualOldNativeReverseLikelihoodAnchors432,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h
    · subst x; simp
    · subst x
      have hq:toNativeSite (fromNativeSite q)=q:=by
        funext i
        exact fromNativeSiteCoord _ i
      calc
        dist q (toNativeSite (advance (fromNativeSite q) j))=
          dist (toNativeSite (fromNativeSite q)) (toNativeSite (advance (fromNativeSite q) j)):=by rw [hq]
        _≤1:=actualOldNativeMandatoryCoarseAdvanceDist432 (fromNativeSite q) j

variable {F B C K A H:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq K]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(L:ℕ)
 (selected:H→A→Bool)(anchor:EnergyRow H F B C K A→NativeSite m)(covered:XuGap.ActualFiniteSU2OverlapU01.Site n→Bool)(active:Link n→Bool)
local notation "PrTy" => ActualOldNativeOwnerProfileKey432 F B n
local notation "TagTy" => ActualOldNativeReverseLikelihoodKey432 m
local notation "Key" => (XuGap.ActualGeneratedMandatorySplit851.PhysicalMandatory (F := F) (B := B) (C := C) (K0 := K) (De := Link n) (Tag := TagTy) (Pr := PrTy) selected)
local notation "anchors" =>physicalMandatoryAnchors selected anchor
  (actualOldNativeDetPhysicalAnchors432 (m:=m) L) actualOldNativeReverseLikelihoodAnchors432
  (actualOldNativeOwnerProfileAnchors432 X L covered active)
theorem actualOldNativePhysicalMandatoryAnchorDiameter432
    (hn:n=L*m)(r:ℝ)(hr:1≤r)(l:Key)(x y:NativeSite m)
    (hx:x∈anchors l)(hy:y∈anchors l):dist x y≤8*r:=by
  classical
  rcases l with e|l
  · simp only [physicalMandatoryAnchors,Sum.elim_inl,Finset.mem_singleton] at hx hy
    subst x; subst y
    simp; linarith
  rcases l with e|l
  · have h1:=actualOldNativeMandatoryLinkRootDist432 L hn e x hx
    have h2:=actualOldNativeMandatoryLinkRootDist432 L hn e y hy
    linarith [dist_triangle x (nativeCenteredParent (m:=m) L e.1) y,
      dist_comm x (nativeCenteredParent (m:=m) L e.1)]
  rcases l with e|p
  · have h1:=actualOldNativeMandatoryLikelihoodRootDist432 e x hx
    have h2:=actualOldNativeMandatoryLikelihoodRootDist432 e y hy
    linarith [dist_triangle x e.1 y,dist_comm x e.1]
  exact actualOldNativeMandatoryProfileAnchorDiameter432 X L hn r hr covered active p x y hx hy
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeMandatoryLikelihoodRootDist432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativePhysicalMandatoryAnchorDiameter432
