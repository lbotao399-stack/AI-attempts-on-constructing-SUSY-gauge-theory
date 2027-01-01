import ActualOldRawFrameBoxBound432
import Step05ActualFirstRawMIDTaggedPredictor432
import Step05ActualFirstMIDRawSharedProtectedFrameL1_432
import Step05ActualFirstMIDRawSharedInternalEdgeEquiv432
import Step05ActualFirstMIDRawSharedPairTotalL1_432
import Step05ActualFirstMIDRawPatchFaceBoxPrice432
import Step05ActualFirstMIDRawFallbackFrameInternalL1_432

/-! Exact first MID specialization of the old one-grid geometric proof. Only the genuine actual first lifted site table T and its raw predictor geometry are used; no old numerical copied table is supplied. Source-only, unreplayed. -/
/-! Actual same common gauge price of the protected OR eligible
fallback frame in one of the four endpoint patches. Both
branches use the same actual selected RawGeo p^4 site bank,
no global weak-field assumption. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualPhysicalRowPriceBinding851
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
local notation "RF" => ActualOldRawPatchFace432 Lift
variable (p:ℕ)(eP:It≃ActualOldFramePatchIndex432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=Lift i)


theorem actualFirstMIDRawFrameBoxBound432
    (X:Input (n:=N.val)(m:=M.val)(F:=F)(B:=RegisteredBond M.val)(C:=C)(K:=RegisteredComplement M.val))
    (hFine:∀q,X.fx q=q.1 ∧ X.fμ q=orderedFaceAxis q.2 0 ∧ X.fν q=orderedFaceAxis q.2 1)
    (hp:0<p)(K:ℕ)(hLarge:p+2*step.L≤K*step.L)(hpn:p≤N.val)
    (hCn:0≤Cn)(f:C)(k:Fin 4)(g:Site N.val→SU2)(a:Site M.val→TagA)
    (hElig:¬rawSiteOK432 G X.U (actualOldCoarseBoundaryVertex432 f k)→
      rawSiteEligible432 G X.U (actualOldCoarseBoundaryVertex432 f k) (a (actualOldCoarseBoundaryVertex432 f k)))
    (hInternal:actualOldRawSharedInternalChord432 (step:=step)(hNM:=hNM) p
       (gaugeFrame g X.U) (actualOldCoarseBoundaryVertex432 f k)≤
      4*(K:ℝ)*(step.L:ℝ)*∑q∈actualOldRegisteredFineBox432 step.L (K+2) f,chord (X.fineGroup q)):
    ∃c:SU2,
      ∑i:It,chord (c⁻¹*rawSelectedFrame432 G X.U a (actualOldCoarseBoundaryVertex432 f k) i*
        (g (G.site (actualOldCoarseBoundaryVertex432 f k) i))⁻¹)≤
      actualOldFrameBoxConstant432 K Cn*(step.L:ℝ)^2*
        ∑q∈actualOldRegisteredFineBox432 step.L (K+2) f,chord (X.fineGroup q):=by
  classical
  let y:=actualOldCoarseBoundaryVertex432 f k
  let Bsum:=∑q∈actualOldRegisteredFineBox432 step.L (K+2) f,chord (X.fineGroup q)
  have hB:0≤Bsum:=Finset.sum_nonneg fun _ _=>Real.sqrt_nonneg _
  have hL:1≤(step.L:ℝ):=by exact_mod_cast step.hL
  have hpK:(p:ℝ)≤(K:ℝ)*(step.L:ℝ):=by exact_mod_cast (show p≤K*step.L by omega)
  have hSite:Function.Injective (G.site y):=by
    intro i j hij
    apply eP.injective
    apply actualOldFramePatchSiteInjective432 (fineCenter step.L step.hL hNM y) p hpn
    unfold actualOldFramePatchSite432
    rw [hLift,hLift]
    exact hij
  by_cases hOK:rawSiteOK432 G X.U y
  · obtain ⟨c,hc⟩:=actualFirstMIDRawSharedProtectedFrameInternalL1_432 T axialDecode member decode δF δQ Cn
      p eP hLift hp X.U g a y hOK
    refine ⟨c,hc.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hInternal (by positivity)).trans ?_
    unfold actualOldFrameBoxConstant432
    nlinarith [mul_le_mul_of_nonneg_right hpK (show 0≤(K:ℝ)*step.L*Bsum by positivity)]
  · obtain ⟨c,hc⟩:=actualFirstMIDRawFallbackFrameInternalL1_432 T axialDecode member decode δF δQ Cn
      p eP hLift hp X.U a y g hSite hOK (hElig hOK)
    have hf:=actualFirstMIDRawPatchFaceBoxPrice432 T axialDecode member decode δF δQ Cn
      p eP hLift X hFine hp K hLarge f k hSite
    dsimp only at hf
    refine ⟨c,hc.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hf hCn) hInternal) (by positivity)).trans ?_
    unfold actualOldFrameBoxConstant432
    nlinarith [mul_le_mul_of_nonneg_right hpK (show 0≤Cn*Bsum+4*(K:ℝ)*step.L*Bsum by positivity),
      mul_le_mul_of_nonneg_left hL (show 0≤(K:ℝ)*Cn*(step.L:ℝ)*Bsum by positivity)]

end Step17Source.Occupied.Marked
