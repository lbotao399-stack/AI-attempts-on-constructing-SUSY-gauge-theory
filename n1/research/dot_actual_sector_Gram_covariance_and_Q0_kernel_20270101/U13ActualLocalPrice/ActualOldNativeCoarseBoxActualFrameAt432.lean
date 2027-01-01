import ActualOldNativeCoarseBoxFromActualFrameAt432
import ActualOldNativeCoarseBoxFromActualFrameL1432
import ActualOldNativeRawFrameBoxBound432
import ActualOldNativeCommonCoarseBoxLinkPrice432
import ActualOldNativeCoarseBoxRoster432
import ActualOldNativeCoarseBoxFaceRoster432

/-! Actual original (10.4) mean/sample branch: the prescribed
common frame weighted connector L1 gives a bound for the same raw
chosen predictor. Both min and sampled branches, no small-field
assumption and no reselecting an independent minimizer. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualNativeQuaternionChord851 XuGap.ActualPredictorTrueMean851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualRepairPathCompatibility851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4 → Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val → TagA → I×FrameOrder)
variable (member:Link M.val → TagB → I)(decode:Link M.val → (Fin step.J → Fin 4 → Fin step.L) → TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn



variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (U Ubar:Config N.val)(W:Config M.val)(cut:ℕ)
variable (a:Site M.val → TagA)(b:Link M.val → TagB)(hδ1:δQ<1)
local notation "Q"=>rawPredictor432 G U a b hδ1.le
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q cut
local notation "C"=>RegisteredFace M.val

variable (p K:ℕ)(eP:I≃ActualStationaryRectPoint432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)
include hLift

/-- Full actual same original Q coarse (10.5), with the genuine common larger rectangle, actual selected frames and registered physical enlarged Box. -/
theorem actualOldNativeCoarseBoxActualFrameAt432
    (hp:0<p)(hJ:0<step.J)(hδ:0<δQ)(hm:1<M.val)(hCn:0≤Cn)
    (hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤K*step.L)
    (hMem:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (q:C)(hElig:∀k:Fin 4,let y:=actualOldNativeCoarseBoundaryVertex432 q k
      ¬ rawSiteOK432 G U y → rawSiteEligible432 G U y (a y)):
    chord ((X).coarseGroup q)≤
      (∑r∈actualOldNativeRegisteredFineBox432 step.L (K+2) q,
        (4*(2/δQ)*(2*actualOldFrameBoxConstant432 K Cn+4*(K:ℝ))*((step.L:ℝ)^2)⁻¹)*chord ((X).fineGroup r))+
      ∑e∈actualOldNativeCoarseBoundarySet432 q,chord ((X).noiseGroup e):=by
  classical
  let Bsum:=fun q:C=>∑r∈actualOldNativeRegisteredFineBox432 step.L (K+2) q,chord ((X).fineGroup r)
  have hB:∀q,0≤Bsum q:=fun _=>Finset.sum_nonneg (fun _ _=>Real.sqrt_nonneg _)
  have hSiteRead:∀y i,(G).site y i=actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p (eP i):=by
    intro y i
    unfold actualOldFramePatchSite432;rw [hLift];rfl
  have hSite:∀y,Function.Injective ((G).site y):=by
    intro y i j hij
    apply eP.injective
    apply actualOldFramePatchSiteInjective432 (fineCenter step.L step.hL hNM y) p (by omega)
    rw [←hSiteRead,←hSiteRead];exact hij
  have hFine:∀r:RegisteredFace N.val,(X).fx r=r.1 ∧ (X).fμ r=orderedFaceAxis r.2 0 ∧ (X).fν r=orderedFaceAxis r.2 1:=by
    intro r;exact ⟨rfl,rfl,rfl⟩
  have hcommon:∃g:Site N.val → SU2,
      (∀k:Fin 4,(actualOldNativeRawSharedInternalChord432 (step:=step) (hNM:=hNM) p
        (actualOldLocalGaugeField432 g U) (actualOldNativeCoarseBoundaryVertex432 q k))≤4*(K:ℝ)*(step.L:ℝ)*Bsum q)∧
      (∀i:Fin 4,let e:=actualOldNativeCoarseBoundaryRead432 q i
        (∑f∈actualOldNativeStraightReadSet432 ((G).site e.1) step.L e.2,
          chord (actualOldLocalGaugeField432 g U f))≤4*(K:ℝ)*(step.L:ℝ)*Bsum q):=by
    obtain ⟨g,h1,h2⟩:=actualOldCommonCoarseBoxLinkPrice432 U p step.L hp step.hL hNM hLarge q (Equiv.refl _)
    have hf:=actualOldRectOrderedFaceBoxBound432 X hFine step.L (p+2*step.L) K step.hL hNM hSize hLarge q
    have hsz:((p+2*step.L:ℕ):ℝ)≤(K:ℝ)*(step.L:ℝ):=by exact_mod_cast hSize
    have hprice:2*((p+2*step.L:ℕ):ℝ)*actualOldRectOrderedFaceSum432 U (fineCenter step.L step.hL hNM q.1) (p+2*step.L)≤
      4*(K:ℝ)*(step.L:ℝ)*Bsum q:=by
      change actualOldRectOrderedFaceSum432 U (fineCenter step.L step.hL hNM q.1) (p+2*step.L)≤2*Bsum q at hf
      calc
        _≤2*((p+2*step.L:ℕ):ℝ)*(2*Bsum q):=mul_le_mul_of_nonneg_left hf (by positivity)
        _=4*((p+2*step.L:ℕ):ℝ)*Bsum q:=by ring
        _≤4*(K:ℝ)*(step.L:ℝ)*Bsum q:=by
          have h0:=mul_le_mul_of_nonneg_right hsz (hB q)
          nlinarith only [h0]
    refine ⟨g,fun k=>(h1 k).trans hprice,?_⟩
    intro i
    let e:=actualOldNativeCoarseBoundaryRead432 q i
    have he:actualOldNativeStraightReadSet432 ((G).site e.1) step.L e.2=
      actualOldStraightPatchReadSet432 (fineCenter step.L step.hL hNM e.1) p step.L e.2:=by
      ext f
      unfold actualOldNativeStraightReadSet432 actualOldStraightPatchReadSet432
      simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
      apply exists_congr
      intro k
      constructor
      · rintro ⟨j,rfl⟩;exact ⟨eP j,by simp [actualOldNativeStraightRead432,actualOldStraightPatchRead432,hSiteRead]⟩
      · rintro ⟨x,rfl⟩;exact ⟨eP.symm x,by simp [actualOldNativeStraightRead432,actualOldStraightPatchRead432,hSiteRead]⟩
    dsimp only
    rw [he]
    exact (h2 i).trans hprice
  obtain ⟨g,hg⟩:=hcommon
  have hframes:∀y:Site M.val,(∃k:Fin 4,actualOldNativeCoarseBoundaryVertex432 q k=y) → 
    ∃c:SU2,∑i:I,chord (c⁻¹*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹)≤
      actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum q:=by
    intro y hy
    obtain ⟨k,rfl⟩:=hy
    exact actualOldRawFrameBoxBound432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift X hFine hp K hSize (by omega) hCn q k g a (hElig k) (hg.1 k)
  let c:=fun y=>if h:∃k:Fin 4,actualOldNativeCoarseBoundaryVertex432 q k=y then Classical.choose (hframes y h) else 1
  have hc:∀y,(∃k:Fin 4,actualOldNativeCoarseBoundaryVertex432 q k=y) → 
    (∑i:I,chord ((c y)⁻¹*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹))≤actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum q:=by
    intro y hy; simp only [c,hy,dif_pos]; exact Classical.choose_spec (hframes y hy)
  exact actualOldNativeCoarseBoxFromActualFrameAt432 (hNM:=hNM) T axialDecode member decode δF δQ Cn S row v U Ubar W cut a b hδ1 hJ hδ hm (K+2)
    (actualOldFrameBoxConstant432 K Cn) (4*(K:ℝ)) (by unfold actualOldFrameBoxConstant432;positivity) (by positivity)
    hSite hMem q g c (by
      intro i
      dsimp only
      intro y hy
      have hcorner:∃k:Fin 4,actualOldNativeCoarseBoundaryVertex432 q k=y:=by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with rfl|rfl
        · exact ⟨actualOldBoundaryStartCorner432 i,(actualOldBoundaryStoredStartCorner432 q i).symm⟩
        · exact ⟨actualOldBoundaryEndCorner432 i,(actualOldBoundaryStoredEndCorner432 q i).symm⟩
      exact hc y hcorner) (fun i=>hg.2 i)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseBoxActualFrameAt432
