import ActualOldRawTaggedLocalBoxPhysical432
import Step05ActualFirstRawMIDTaggedPredictor432
import Step05ActualFirstMIDRawSharedProtectedFrameL1_432
import Step05ActualFirstMIDRawSharedInternalEdgeEquiv432
import Step05ActualFirstMIDRawSharedPairTotalL1_432
import Step05ActualFirstMIDRawPatchFaceBoxPrice432
import Step05ActualFirstMIDRawFallbackFrameInternalL1_432
import Step05ActualFirstMIDRawFrameBoxBound432

/-! Exact first MID specialization of the old one-grid geometric proof. Only the genuine actual first lifted site table T and its raw predictor geometry are used; no old numerical copied table is supplied. Source-only, unreplayed. -/
/-! Local one-face actual live hBox; only four endpoint fallback eligibility. Source math, native pending. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualCoarseBoxChord851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualAffectedCoarseBoxPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
  XuGap.ActualRepairedGaugeFrame851
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=It))
local notation "Lift" => T.lift
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualFirstRawMIDTaggedGeometry432 N M step.L step.J T step.hL hNM axialDecode member decode δF δQ Cn
local notation "C" => RegisteredFace M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)

theorem actualFirstMIDRawTaggedLocalBoxPhysical432
    (X:I)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδ:0<δQ)(hδ1:δQ<1)(hCn:0≤Cn)
    (hQ:X.Q=rawPredictor432 G X.U a b hδ1.le)
    (z:C×Fin 3)
    (hElig:∀k:Fin 4,let y:=actualOldCoarseBoundaryVertex432 z.1 k;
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
    (hMember:∀e d,Lift (member e (decode e d))=actualOldOrderedOffset432 step.L step.J d):
    chord (X.coarseGroup z.1)≤
      fineBoxValue X (actualOldRegisteredFineBox432 step.L (K+2))
        (actualOldFullBoxCoef432 step.L K Cn δQ) z+
      noiseBoxValue X actualOldCoarseBoundarySet432 z:=by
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
  have hcommon:∀f:C,∃g:Site N.val→SU2,
      (∀k:Fin 4,actualOldRawSharedInternalChord432 (step:=step)(hNM:=hNM) p
        (gaugeFrame g X.U) (actualOldCoarseBoundaryVertex432 f k)≤4*(K:ℝ)*(step.L:ℝ)*Bsum f)∧
      (∀s:Fin 4,let e:=actualOldCoarseBoundaryRead432 f s
        (∑q∈actualOldStraightPatchReadSet432 (fineCenter step.L step.hL hNM e.1) p step.L e.2,
          chord (gaugeFrame g X.U q))≤4*(K:ℝ)*(step.L:ℝ)*Bsum f):=by
    intro f
    obtain ⟨g,hg1,hg2⟩:=actualOldCommonCoarseBoxLinkPrice432 X.U p step.L hp step.hL hNM hLarge f (Equiv.refl _)
    have hf:=actualOldRectOrderedFaceBoxBound432 X hFine step.L (p+2*step.L) K step.hL hNM hSize hLarge f
    have hsz:((p+2*step.L:ℕ):ℝ)≤(K:ℝ)*(step.L:ℝ):=by exact_mod_cast hSize
    have hprice:2*((p+2*step.L:ℕ):ℝ)*
        actualOldRectOrderedFaceSum432 X.U (fineCenter step.L step.hL hNM f.1) (p+2*step.L)≤
      4*(K:ℝ)*(step.L:ℝ)*Bsum f:=by
      have h:=mul_le_mul_of_nonneg_left hf (show 0≤2*((p+2*step.L:ℕ):ℝ) by positivity)
      dsimp [Bsum] at *
      nlinarith [mul_le_mul_of_nonneg_right hsz (hnB f)]
    exact ⟨g,fun k=>(hg1 k).trans hprice,fun s=>(hg2 s).trans hprice⟩
  choose g hg using hcommon
  have hframes:∀y:Site M.val,(∃k:Fin 4,actualOldCoarseBoundaryVertex432 z.1 k=y)→
    ∃c:SU2,∑i:It,chord (c⁻¹*rawSelectedFrame432 G X.U a y i*(g z.1 (G.site y i))⁻¹)≤
      actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum z.1:=by
    intro y hy
    obtain ⟨k,rfl⟩:=hy
    exact actualFirstMIDRawFrameBoxBound432 T axialDecode member decode δF δQ Cn p eP hLift X hFine hp K hSize hpn
      hCn z.1 k (g z.1) a (hElig k) ((hg z.1).1 k)
  let c:=fun y=>if h:∃k:Fin 4,actualOldCoarseBoundaryVertex432 z.1 k=y then
    Classical.choose (hframes y h) else 1
  have hc:∀y,(∃k:Fin 4,actualOldCoarseBoundaryVertex432 z.1 k=y)→
    (∑i:It,chord ((c y)⁻¹*rawSelectedFrame432 G X.U a y i*(g z.1 (G.site y i))⁻¹))≤
      actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum z.1:=by
    intro y hy
    simp only [c,hy,dif_pos]
    exact Classical.choose_spec (hframes y hy)
  let f:=z.1
  let box:=actualOldRegisteredFineBox432 step.L (K+2)
  let kcoef:=actualOldFullBoxCoef432 step.L K Cn δQ
  have hPos : ∀s:Fin 4, let e:=actualOldCoarseBoundaryRead432 f s;
    chord ((c e.1)⁻¹*X.Q e*c (advance e.1 e.2))≤
      (∑p∈box f,kcoef*chord (X.fineGroup p))/4 := by
    intro s
    let e:=actualOldCoarseBoundaryRead432 f s
    have hf:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),
        (∑x:ActualOldFramePatchIndex432 p,chord ((c y)⁻¹*rawSelectedFrame432 G X.U a y (eP.symm x)*
          (g f (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p x))⁻¹))≤
        actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum f:=by
      intro y hy
      have hcorner:∃k:Fin 4,actualOldCoarseBoundaryVertex432 f k=y:=by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with rfl|rfl
        · exact ⟨actualOldBoundaryStartCorner432 s,(actualOldBoundaryStoredStartCorner432 f s).symm⟩
        · exact ⟨actualOldBoundaryEndCorner432 s,(actualOldBoundaryStoredEndCorner432 f s).symm⟩
      rw [←eP.sum_comp]
      simpa [←hSite,Equiv.symm_apply_apply] using hc y hcorner
    have hq:=actualOldRawTaggedBondBoxL1PositiveJ432 step.L step.J p step.hL hJ hNM hodd hp hpn hcap
      G rfl eP hSite hMembers X.U a b (g f) c e hδ hδ1
      (actualOldFrameBoxConstant432 K Cn) (4*(K:ℝ)) (Bsum f) hf ((hg f).2 s)
    rw [←hQ] at hq
    refine hq.trans_eq ?_
    unfold actualOldFullBoxCoef432 Bsum
    rw [←Finset.mul_sum]
    ring
  have hPred : ∀i:Fin 4,chord ((actualOldCoarseBoundaryFrame432 (fun _=>c) f i)⁻¹*
    actualOldCoarseBoundaryValue432 X.Q f i*actualOldCoarseBoundaryFrame432 (fun _=>c) f (i+1))≤
      (∑p∈box f,kcoef*chord (X.fineGroup p))/4 := by
    intro i
    rw [actualOldCoarseBoundaryFrameRead432]
    exact hPos i
  have h:=actualCoarseBox
    (actualOldCoarseBoundaryValue432 X.V f) (actualOldCoarseBoundaryValue432 X.Q f)
    (actualOldCoarseBoundaryFrame432 (fun _=>c) f) (∑p∈box f,kcoef*chord (X.fineGroup p)) hPred
  rw [actualOldCoarseBoundaryProduct432,show
      plaquetteGroup X.V f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)=X.coarseGroup f by
      simp [Input.coarseGroup,(hCoarse f).1,(hCoarse f).2.1,(hCoarse f).2.2]] at h
  simp_rw [actualOldCoarseBoundaryNoiseRead432] at h
  simp_rw [←show ∀ b,chord (X.noiseGroup b)=chord (X.V b*(X.Q b)⁻¹) by
      intro b; simp [Input.noiseGroup,hBond b]] at h
  rw [actualOldCoarseBoundarySum432 hM cutC] at h
  simpa [fineBoxValue,noiseBoxValue,f,box,kcoef,add_comm] using h

end Step17Source.Occupied.Marked
