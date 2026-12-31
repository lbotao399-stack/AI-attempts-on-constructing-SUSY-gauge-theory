import ActualOldSignedLocalFrameEligibility432

/-! Actual signed owner-local hBox from the same true live H1/profile and actual raw tag read. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.NativeSchwartz
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualAffectedCoarseBoxPrice851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) step hNM cutF V)
local notation "Lift" => (T.sites actualFirstIdentityChannel432).lift
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
variable (X0 Xh:I)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
variable (hFine0:∀q,X0.fx q=q.1 ∧ X0.fμ q=orderedFaceAxis q.2 0 ∧ X0.fν q=orderedFaceAxis q.2 1)
variable (hFineh:∀q,Xh.fx q=q.1 ∧ Xh.fμ q=orderedFaceAxis q.2 0 ∧ Xh.fν q=orderedFaceAxis q.2 1)
variable (hU:Xh.U=actualOldOrdinarySignedNativeField432 N cutF X0.U h)
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "sites" => generatedSeedSites X0 step.L (fun x=>x) Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent sites r)(C0:originalFullSeedComponent851 sites r)
variable (hr:0≤r)(hAC:A∈actualInnerOwnersOfFull sites r C0)
variable (covered:Site N.val→Bool)(active:Link N.val→Bool)
local notation "Pr" => ActualOldOwnerProfileKey432 F B N.val
local notation "queries" => generatedProfileRows sites r C0
  actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 X0 step.L covered active)
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(bad:Site N.val→Bool)(rlink:Link N.val→ℝ)
variable (hLive:∀l∈queries,actualOldOwnerProfileValue432 X0 χ rho δ W cchart Sf Sn covered bad active rlink l≠0)
variable (ht:0<X0.t)(hδ:0<δ)(hχ:∀u,4≤u→χ u=0)
variable (p K:ℕ)(eP:It≃ActualOldFramePatchIndex432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=Lift i)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
variable (a0:Site M.val→TagA)(b0:Link M.val→TagB)
-- The literal transformed raw tag receipt transfers site likelihood
-- from the physical key on X0 to the actual chart key on Xh.
variable (hLikTransport:∀y,rawReverseLikelihood432 G Xh.U a b (toNativeSite y,none)=
  rawReverseLikelihood432 G X0.U a0 b0 (actualOldSignedCoarseAnchor432 cutC h y,none))
variable (hLikLive:∀l∈generatedLikelihoodRows sites r C0 actualOldReverseLikelihoodAnchors432,
  rawReverseLikelihood432 G X0.U a0 b0 l≠0)


/-- True local affected output face in the signed physical owner. Its
transported origin displacement D is from the original exact cut.
Only the true four boundary corner eligibility receipts are used. -/
theorem actualOldSignedLiveCoarseBox432
    (hδQ:0<δQ)(hδQ1:δQ<1)(hCn:0≤Cn)
    (hQ:Xh.Q=rawPredictor432 G Xh.U a b hδQ1.le)
    (hCoarse:∀q,Xh.cx q=q.1 ∧ Xh.cμ q=orderedFaceAxis q.2 0 ∧ Xh.cν q=orderedFaceAxis q.2 1)
    (hBond:∀q,Xh.bond q=q)(hM:2≤M.val)
    (hp:0<p)(hJ:0<step.J)(hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤K*step.L)
    (hodd:2*((step.L-1)/2)=step.L-1)(hcap:step.J*((step.L-1)/2)≤(p-1)/2)
    (hMember:∀e d,Lift (member e (decode e d))=actualOldOrderedOffset432 step.L step.J d)
    (hR:((K+2:ℕ):ℝ)≤r)(hsmall:96*(p:ℝ)^10*(2*δ*X0.t)<δF)
    (x:NativeSite M.val)(hx:actualInnerMask sites r A x=true)
    (z:C×Fin 3)(D:ℝ)(hD:D+2≤297*r)
    (hd:dist x (actualOldSignedCoarseAnchor432 cutC h z.1.1)≤D):
    chord (Xh.coarseGroup z.1)≤
      fineBoxValue Xh (actualOldRegisteredFineBox432 step.L (K+2))
        (actualOldFullBoxCoef432 step.L K Cn δQ) z+
      noiseBoxValue Xh actualOldCoarseBoundarySet432 z:=by
  have hElig:∀k:Fin 4,let y:=actualOldCoarseBoundaryVertex432 z.1 k;
      ¬rawSiteOK432 G Xh.U y→rawSiteEligible432 G Xh.U y (a y):=by
    intro k
    let y:=actualOldCoarseBoundaryVertex432 z.1 k
    have hd':dist x (actualOldSignedCoarseAnchor432 cutC h y)≤297*r:=by
      apply (dist_triangle _ (actualOldSignedCoarseAnchor432 cutC h z.1.1) _).trans
      exact (add_le_add hd (actualOldSignedBoundaryCornerDist432 cutC h z.1 k)).trans hD
    exact actualOldSignedLocalFrameEligibility432 T axialDecode member decode δF δQ Cn X0 Xh cutC h
      hFine0 hFineh hU Sf Sn Bad r A C0 hr hAC covered active χ rho δ W cchart bad rlink hLive ht hδ hχ
      p K eP hLift a b a0 b0 hLikTransport hLikLive hp (by omega) (by omega) hodd hR hsmall
      x hx y hd'
  exact actualOldRawTaggedLocalBoxPhysical432 T axialDecode member decode δF δQ Cn
    Xh a b hδQ hδQ1 hCn hQ z hElig hFineh hCoarse hBond hM cutC p K hp hJ
    hLarge hSize hodd hcap eP hLift hMember

end
end Step17Source.Occupied.Marked
