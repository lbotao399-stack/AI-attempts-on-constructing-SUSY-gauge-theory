import OriginalActualPhysicalRowInputCore851
import ActualOldNativeRawPatchFaceBoxPrice432
import ActualOldNativeRawSharedNormalizedPairL1432

/-! Actual same common gauge price of the protected OR eligible
fallback frame in one of the four endpoint patches. Both
branches use the same actual selected RawGeo p^4 site bank,
no global weak-field assumption. Source-only. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 200000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=It))

local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
local notation "RF" => ActualOldRawPatchFace432 T.lift
variable (p:ℕ)(eP:It≃ActualStationaryRectPoint432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)

def actualOldFrameBoxConstant432(K:ℕ)(Cn:ℝ):ℝ:=260*(K:ℝ)^2+(K:ℝ)*Cn

include hLift decode

theorem actualOldRawFrameBoxBound432
    (X:XuGap.ActualPhysicalRowPriceBinding851.Input (n:=N.val) (m:=M.val) (F:=(RegisteredFace N.val)) (B:=RegisteredBond M.val) (C:=(RegisteredFace M.val)) (K:=RegisteredComplement M.val))
    (hFine:∀q,X.fx q=q.1 ∧ X.fμ q=orderedFaceAxis q.2 0 ∧ X.fν q=orderedFaceAxis q.2 1)
    (hp:0<p)(K:ℕ)(hLarge:p+2*step.L≤K*step.L)(hpn:p≤N.val)
    (hCn:0≤Cn)(f:(RegisteredFace M.val))(k:Fin 4)(g:Site N.val→SU2)(a:Site M.val→TagA)
    (hElig:¬rawSiteOK432 G X.U (actualOldNativeCoarseBoundaryVertex432 f k)→
      rawSiteEligible432 G X.U (actualOldNativeCoarseBoundaryVertex432 f k) (a (actualOldNativeCoarseBoundaryVertex432 f k)))
    (hInternal:actualOldNativeRawSharedInternalChord432 (step:=step) (hNM:=hNM) p
       (actualOldLocalGaugeField432 g X.U) (actualOldNativeCoarseBoundaryVertex432 f k)≤
      4*(K:ℝ)*(step.L:ℝ)*∑q∈actualOldNativeRegisteredFineBox432 (N:=N) step.L (K+2) f,chord (X.fineGroup q)):
    ∃c:SU2,
      ∑i:It,chord (c⁻¹*rawSelectedFrame432 G X.U a (actualOldNativeCoarseBoundaryVertex432 f k) i*
        (g ((G).site (actualOldNativeCoarseBoundaryVertex432 f k) i))⁻¹)≤
      actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*
        ∑q∈actualOldNativeRegisteredFineBox432 (N:=N) step.L (K+2) f,chord (X.fineGroup q):=by
  classical
  let y:=actualOldNativeCoarseBoundaryVertex432 f k
  let Bsum:=∑q∈actualOldNativeRegisteredFineBox432 (N:=N) step.L (K+2) f,chord (X.fineGroup q)
  have hB:0≤Bsum:=Finset.sum_nonneg fun _ _=>Real.sqrt_nonneg _
  have hK:0≤(K:ℝ):=by positivity
  change _≤4*(K:ℝ)*(step.L:ℝ)*Bsum at hInternal
  have hL:1≤(step.L:ℝ):=by exact_mod_cast step.hL
  have hpK:(p:ℝ)≤(K:ℝ)*(step.L:ℝ):=by exact_mod_cast (show p≤K*step.L by omega)
  have hSite:Function.Injective ((G).site y):=by
    intro i j hij
    apply eP.injective
    apply actualOldFramePatchSiteInjective432 (fineCenter step.L step.hL hNM y) p hpn
    unfold actualOldFramePatchSite432
    rw [hLift,hLift]
    exact hij
  by_cases hOK:rawSiteOK432 G X.U y
  · obtain ⟨c,hc⟩:=actualOldNativeRawSharedProtectedInternalL1432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      p eP hLift X.U a g y hp hOK
    refine ⟨c,hc.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hInternal (by positivity)).trans ?_
    change 64*(p:ℝ)*(4*(K:ℝ)*(step.L:ℝ)*Bsum)≤actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum
    have h0:=mul_le_mul_of_nonneg_right hpK (show 0≤256*(K:ℝ)*(step.L:ℝ)*Bsum by positivity)
    unfold actualOldFrameBoxConstant432
    nlinarith only [h0,show 0≤(4*(K:ℝ)^2+(K:ℝ)*Cn)*(step.L:ℝ)^2*Bsum by positivity]
  · obtain ⟨c,hc⟩:=actualOldNativeRawSharedFallbackInternalL1432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      p eP hLift X.U a g y hp hSite hOK (hElig hOK)
    have hf:=actualOldRawPatchFaceBoxPrice432 (hNM:=hNM) T
      p eP hLift X hFine hp K hLarge f k hSite
    dsimp only at hf
    change _≤Bsum at hf
    refine ⟨c,hc.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hf hCn) hInternal) (by positivity)).trans ?_
    change (p:ℝ)*(Cn*Bsum+4*(K:ℝ)*(step.L:ℝ)*Bsum)≤actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*Bsum
    have h0:=mul_le_mul_of_nonneg_right hpK (show 0≤Cn*Bsum+4*(K:ℝ)*(step.L:ℝ)*Bsum by positivity)
    have h1:=mul_le_mul_of_nonneg_left hL (show 0≤(K:ℝ)*Cn*(step.L:ℝ)*Bsum by positivity)
    unfold actualOldFrameBoxConstant432
    nlinarith only [h0,h1,show 0≤256*(K:ℝ)^2*(step.L:ℝ)^2*Bsum by positivity]

end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldRawFrameBoxBound432
