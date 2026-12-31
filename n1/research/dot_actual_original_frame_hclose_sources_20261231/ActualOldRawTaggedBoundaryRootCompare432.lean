import ActualOldTreeSliceRootPathPrice432

/-! Original actual (10.6) common axial box root path comparison with literal retained path read roster and actual selected predictor. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualCoarseBoxChord851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualAffectedCoarseBoxPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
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
local notation "C" => RegisteredFace M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)

theorem actualOldRawTaggedBoundaryRootCompare432
    (X:I)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδ:0<δQ)(hδ1:δQ<1)(hCn:0≤Cn)
    (hQ:X.Q=rawPredictor432 G X.U a b hδ1.le)
    (f:C)(s:Fin 4)
    (hElig:∀k:Fin 4,let y:=actualOldCoarseBoundaryVertex432 f k;
      ¬rawSiteOK432 G X.U y→rawSiteEligible432 G X.U y (a y))
    (hFine:∀q,X.fx q=q.1 ∧ X.fμ q=orderedFaceAxis q.2 0 ∧ X.fν q=orderedFaceAxis q.2 1)
    (hCoarse:∀q,X.cx q=q.1 ∧ X.cμ q=orderedFaceAxis q.2 0 ∧ X.cν q=orderedFaceAxis q.2 1)
    (hBond:∀q,X.bond q=q)
    (hM:2≤M.val)(cutC:Paper.Lattice M)
    (p K:ℕ)(hp:0<p)(hJ:0<step.J)
    (hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤K*step.L)
    (hodd:2*((step.L-1)/2)=step.L-1)(hcap:step.J*((step.L-1)/2)≤(p-1)/2)
    (eP:It≃ActualOldFramePatchIndex432 p)
    (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=Lift i)
    (hMember:∀e d,Lift (member e (decode e d))=actualOldOrderedOffset432 step.L step.J d)
    (γ:List Step)(Len:ℕ)
    (hEnd:let e:=actualOldCoarseBoundaryRead432 f s;
      endSigned (G.site e.1 (G.root e.1)) γ=G.site (advance e.1 e.2) (G.root (advance e.1 e.2)))
    (hLen:γ.length≤Len)
    (hRead:let e:=actualOldCoarseBoundaryRead432 f s;
      (actualRouteReads (G.site e.1 (G.root e.1)) γ).toFinset⊆
        actualOldRectInternalLinkSet432 (fineCenter step.L step.hL hNM f.1) (p+2*step.L)):
    let e:=actualOldCoarseBoundaryRead432 f s
    chord (X.Q e*(signedTransport X.U (G.site e.1 (G.root e.1)) γ)⁻¹)≤
      (2*actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2+
        (2/δQ)*(2*actualOldFrameBoxConstant432 K Cn+4*(K:ℝ))*((step.L:ℝ)^2)⁻¹+
        (Len:ℝ)*4*(K:ℝ)*(step.L:ℝ))*
      ∑q∈actualOldRegisteredFineBox432 step.L (K+2) f,chord (X.fineGroup q):=by
  classical
  have hpn:p≤N.val:=by omega
  have hSite:∀y x,G.site y x=
      actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p (eP x):=by
    intro y i
    unfold actualOldFramePatchSite432
    rw [hLift]
    rfl
  have hMembers:∀e d,
      eP (G.sampleLeft e (G.decode e d))=actualOldSamplePatchIndex432 step.L step.J p hodd hp hcap d ∧
      eP (G.sampleRight e (G.decode e d))=actualOldSamplePatchIndex432 step.L step.J p hodd hp hcap d:=by
    intro e d
    have he:eP (member e (decode e d))=actualOldSamplePatchIndex432 step.L step.J p hodd hp hcap d:=by
      apply actualOldFramePatchOffsetInjective432 p
      rw [hLift,actualOldSamplePatchOffset432,hMember]
    exact ⟨he,he⟩
  let Bsum:=fun f:C=>∑q∈actualOldRegisteredFineBox432 step.L (K+2) f,chord (X.fineGroup q)
  have hnB:∀f,0≤Bsum f:=fun _=>Finset.sum_nonneg (fun _ _=>Real.sqrt_nonneg _)
  let root:=fineCenter step.L step.hL hNM f.1
  obtain ⟨g,hg⟩:=actualOldRectCommonAxialGaugeBound432 X.U root (p+2*step.L)
    (by omega) hLarge (Equiv.refl _)
  have hface:=actualOldRectOrderedFaceBoxBound432 X hFine step.L (p+2*step.L) K step.hL hNM hSize hLarge f
  have hsz:((p+2*step.L:ℕ):ℝ)≤(K:ℝ)*(step.L:ℝ):=by exact_mod_cast hSize
  have hbudget:(∑e∈actualOldRectInternalLinkSet432 root (p+2*step.L),chord (gaugeFrame g X.U e))≤
      4*(K:ℝ)*(step.L:ℝ)*Bsum f:=by
    refine hg.trans ?_
    have hh:=mul_le_mul_of_nonneg_left hface (show 0≤2*((p+2*step.L:ℕ):ℝ) by positivity)
    dsimp [root,Bsum] at *
    nlinarith [mul_le_mul_of_nonneg_right hsz (hnB f)]
  have hpatch:∀k:Fin 4,actualOldRawSharedInternalChord432 (step:=step)(hNM:=hNM) p
        (gaugeFrame g X.U) (actualOldCoarseBoundaryVertex432 f k)≤4*(K:ℝ)*(step.L:ℝ)*Bsum f:=by
    intro k
    unfold actualOldRawSharedInternalChord432
    rw [actualOldRectInternalChordSet432 _ _ p hpn]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (actualOldCoarseBoxSmallPatchLinksSubset432 p step.L hp step.hL hNM f k)
      (fun _ _=>Real.sqrt_nonneg _)).trans hbudget
  have hstraight:let e:=actualOldCoarseBoundaryRead432 f s
    (∑q∈actualOldStraightPatchReadSet432 (fineCenter step.L step.hL hNM e.1) p step.L e.2,
      chord (gaugeFrame g X.U q))≤4*(K:ℝ)*(step.L:ℝ)*Bsum f:=by
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (actualOldCoarseBoxStraightLinksSubset432 p step.L hp step.hL hNM f s)
      (fun _ _=>Real.sqrt_nonneg _)).trans hbudget
  have hframes:∀y:Site M.val,(∃k:Fin 4,actualOldCoarseBoundaryVertex432 f k=y)→
    ∃c:SU2,∑i:It,chord (c⁻¹*rawSelectedFrame432 G X.U a y i*(g (G.site y i))⁻¹)≤
      actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum f:=by
    intro y hy
    obtain ⟨k,rfl⟩:=hy
    exact actualOldRawFrameBoxBound432 T axialDecode member decode δF δQ Cn p eP hLift X hFine hp K hSize hpn
      hCn f k g a (hElig k) (hpatch k)
  let c:=fun y=>if h:∃k:Fin 4,actualOldCoarseBoundaryVertex432 f k=y then
    Classical.choose (hframes y h) else 1
  have hc:∀y,(∃k:Fin 4,actualOldCoarseBoundaryVertex432 f k=y)→
    (∑i:It,chord ((c y)⁻¹*rawSelectedFrame432 G X.U a y i*(g (G.site y i))⁻¹))≤
      actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum f:=by
    intro y hy
    simp only [c,hy,dif_pos]
    exact Classical.choose_spec (hframes y hy)

  let e:=actualOldCoarseBoundaryRead432 f s
  have hCorner:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),
      ∃k:Fin 4,actualOldCoarseBoundaryVertex432 f k=y:=by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact ⟨actualOldBoundaryStartCorner432 s,(actualOldBoundaryStoredStartCorner432 f s).symm⟩
    · exact ⟨actualOldBoundaryEndCorner432 s,(actualOldBoundaryStoredEndCorner432 f s).symm⟩
  have hf:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),
    (∑x:ActualOldFramePatchIndex432 p,chord ((c y)⁻¹*rawSelectedFrame432 G X.U a y (eP.symm x)*
      (g (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p x))⁻¹))≤
       actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum f:=by
    intro y hy
    rw [←eP.sum_comp]
    simpa [←hSite,Equiv.symm_apply_apply] using hc y (hCorner y hy)
  have hq:=actualOldRawTaggedBondBoxL1PositiveJ432 step.L step.J p step.hL hJ hNM hodd hp hpn hcap
    G rfl eP hSite hMembers X.U a b g c e hδ hδ1
    (actualOldFrameBoxConstant432 K Cn) (4*(K:ℝ)) (Bsum f) hf hstraight
  have hroute:actualOldRoutePositiveChord432 (gaugeFrame g X.U) (G.site e.1 (G.root e.1)) γ≤
    (Len:ℝ)*4*(K:ℝ)*(step.L:ℝ)*Bsum f:=by
    have h:=actualOldRouteChordFromReadCap432 (gaugeFrame g X.U) (G.site e.1 (G.root e.1)) γ
      (4*(K:ℝ)*(step.L:ℝ)*Bsum f) (by positivity) (by
        intro a ha
        exact (Finset.single_le_sum (fun _ _=>Real.sqrt_nonneg _)
          (hRead (List.mem_toFinset.mpr ha))).trans hbudget)
    exact h.trans (by
      have hh:=mul_le_mul_of_nonneg_right (show (γ.length:ℝ)≤Len by exact_mod_cast hLen)
        (show 0≤4*(K:ℝ)*(step.L:ℝ)*Bsum f by positivity)
      nlinarith)
  have hresult:=actualOldRawRootPathCompare432 G X.U a b hδ1.le e g c γ hEnd
    (actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum f)
    ((2/δQ)*(2*actualOldFrameBoxConstant432 K Cn+4*(K:ℝ))*((step.L:ℝ)^2)⁻¹*Bsum f)
    ((Len:ℝ)*4*(K:ℝ)*(step.L:ℝ)*Bsum f)
    (fun y hy=>hc y (hCorner y hy)) hq hroute
  rw [←hQ] at hresult
  dsimp [Bsum] at *
  nlinarith only [hresult]

end Step17Source.Occupied.Marked
