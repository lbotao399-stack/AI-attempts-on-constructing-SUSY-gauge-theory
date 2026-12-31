import ActualOldRawFrameBoxBound432
import ActualOldRawTaggedBoxL1PositiveJ432
import ActualOldRegisteredCoarseBoundaryFrame432

/-! Full actual old ordinary physical chord Box estimate
(10.5) on the SAME literal raw tagged predictor and actual
weak or eligible fallback frame. No independently supplied
hPred: one true common axial gauge on physical larger
rectangle, exact frame L1 and true ordered sample bound.
All true rectangle/selected tag receipts explicit. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualAffectedCoarseBoxPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
  XuGap.ActualRepairedGaugeFrame851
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

def actualOldFullBoxCoef432(L K:ℕ)(Cn δQ:ℝ):ℝ:=
  4*(2/δQ)*(2*actualOldFrameBoxConstant432 K Cn+4*(K:ℝ))*((L:ℝ)^2)⁻¹

theorem actualOldRawTaggedFullBoxPhysical432
    (X:I)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδ:0<δQ)(hδ1:δQ<1)(hCn:0≤Cn)
    (hQ:X.Q=rawPredictor432 G X.U a b hδ1.le)
    (hElig:∀y,¬rawSiteOK432 G X.U y→rawSiteEligible432 G X.U y (a y))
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
    ∀z:C×Fin 3,chord (X.coarseGroup z.1)≤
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
  have hframes:∀f:C,∀y:Site M.val,(∃k:Fin 4,actualOldCoarseBoundaryVertex432 f k=y)→
    ∃c:SU2,∑i:It,chord (c⁻¹*rawSelectedFrame432 G X.U a y i*(g f (G.site y i))⁻¹)≤
      actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum f:=by
    intro f y hy
    obtain ⟨k,rfl⟩:=hy
    exact actualOldRawFrameBoxBound432 T axialDecode member decode δF δQ Cn p eP hLift X hFine hp K hSize hpn
      hCn f k (g f) a (hElig _) ((hg f).1 k)
  let c:=fun f y=>if h:∃k:Fin 4,actualOldCoarseBoundaryVertex432 f k=y then
    Classical.choose (hframes f y h) else 1
  have hc:∀f y,(∃k:Fin 4,actualOldCoarseBoundaryVertex432 f k=y)→
    (∑i:It,chord ((c f y)⁻¹*rawSelectedFrame432 G X.U a y i*(g f (G.site y i))⁻¹))≤
      actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum f:=by
    intro f y hy
    simp only [c,hy,dif_pos]
    exact Classical.choose_spec (hframes f y hy)
  apply actualOldRegisteredCoarseBoxFromPositiveQ432 X hCoarse hBond hM cutC
    (actualOldRegisteredFineBox432 step.L (K+2)) (actualOldFullBoxCoef432 step.L K Cn δQ) c
  intro f e he
  obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp he
  let e:=actualOldCoarseBoundaryRead432 f s
  have hf:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),
      (∑x:ActualOldFramePatchIndex432 p,chord ((c f y)⁻¹*rawSelectedFrame432 G X.U a y (eP.symm x)*
        (g f (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p x))⁻¹))≤
      actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum f:=by
    intro y hy
    have hcorner:∃k:Fin 4,actualOldCoarseBoundaryVertex432 f k=y:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact ⟨actualOldBoundaryStartCorner432 s,(actualOldBoundaryStoredStartCorner432 f s).symm⟩
      · exact ⟨actualOldBoundaryEndCorner432 s,(actualOldBoundaryStoredEndCorner432 f s).symm⟩
    rw [←eP.sum_comp]
    simpa [←hSite,Equiv.symm_apply_apply] using hc f y hcorner
  have hq:=actualOldRawTaggedBondBoxL1PositiveJ432 step.L step.J p step.hL hJ hNM hodd hp hpn hcap
    G rfl eP hSite hMembers X.U a b (g f) (c f) e hδ hδ1
    (actualOldFrameBoxConstant432 K Cn) (4*(K:ℝ)) (Bsum f) hf ((hg f).2 s)
  rw [←hQ] at hq
  refine hq.trans_eq ?_
  unfold actualOldFullBoxCoef432 Bsum
  rw [←Finset.mul_sum]
  ring

end Step17Source.Occupied.Marked
