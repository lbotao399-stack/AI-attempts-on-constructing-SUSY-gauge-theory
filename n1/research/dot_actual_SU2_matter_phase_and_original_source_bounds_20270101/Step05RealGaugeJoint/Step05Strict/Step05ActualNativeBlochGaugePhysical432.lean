import Step05ActualNativeBlochOriginalBlock432
import Step05ActualNativeRtotGaugeCurve432

/-! Return the fixed-cell complex gauge potential to the actual
native real gauge field by the exact physical cell bijection.
The real part suffices because the actual Rtot matrix is real;
no conjugate-symmetric choice of Fourier witnesses is needed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
local notation "L"=>step.L
local notation "C"=>(((step.L-1)/2:ℕ):ℤ)
local notation "D"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Y"=>RawTopOriginalJointTangent432 N M→ℝ
local notation "F"=>rawTopNativeBlochCellField432 L step.hL hNM
local notation "E"=>actualOldNativeSiteEquiv432 M
local notation "cell"=>actualOldUncutPhysicalCellEquiv432 L step.hL hNM
local notation "root"=>fineCenter step.L step.hL hNM
local notation "Q"=>Fin 3→RawTopCoarseFourierSite432 M.val→RawTopBlochCell432 L→ℂ

def rawTopNativeGaugeComplexField432(q:Q)(x:Site N.val)(c:Fin 3):ℂ:=
  q c (E (cell x).1) (cell x).2

def rawTopNativeGaugeRealField432(q:Q)(p:RawTopOriginalGaugeSite432 N):ℝ:=
  (rawTopNativeGaugeComplexField432 (hNM:=hNM) q p.1 p.2).re

theorem rawTopNativeGaugeComplexCell432(q:Q)(c:Fin 3):
    F (fun x=>rawTopNativeGaugeComplexField432 (hNM:=hNM) q x c)=q c:=by
  funext y r
  unfold rawTopNativeBlochCellField432 rawTopNativeGaugeComplexField432
  simp only [Equiv.apply_symm_apply]

theorem rawTopNativeGaugeComplexRead432(q:Q)(c:Fin 3)(y:Site M.val)(r:RawTopBlochCell432 L):
    rawTopNativeGaugeComplexField432 (hNM:=hNM) q ((cell).symm (y,r)) c=q c (E y) r:=by
  unfold rawTopNativeGaugeComplexField432
  rw [Equiv.apply_symm_apply]

theorem rawTopNativeGaugeComplexRootRead432(q:Q)(c:Fin 3)(y:Site M.val)(z:LiftVector):
    rawTopNativeGaugeComplexField432 (hNM:=hNM) q (endSigned (root y) (canonicalRoute z)) c=
      rawTopBlochShiftedCell432 L step.hL (q c) (fun i=>z i+C) (E y):=by
  have hh:=rawTopNativeBlochActualCellRead432 L step.hL hNM (fun x=>rawTopNativeGaugeComplexField432 (hNM:=hNM) q x c) y z
    (endSigned (root y) (canonicalRoute z)) (rawTopNativeBlochRootCoord432 L step.hL hNM y z)
  rwa [rawTopNativeGaugeComplexCell432] at hh

theorem rawTopNativeGaugeBlockPhysical432(q:Q)(c:Fin 3)(y:Site M.val)(i:RawTopBlochSlot432 L)
    (hMember:∀e:Link M.val,∀d:D,member e (decode e d)=T.member d):
    (rawTopNativeBlockGauge432 L step.hL (rawTopNativeBlockActualOffset432 T) (q c) (E y) i).re=
      match i with
      | .inl (r,j)=>(rawTopOriginalRtot432 N M G*ᵥrawTopNativeGaugeRealField432 (hNM:=hNM) q) (.inl (((cell).symm (y,r),j),c))
      | .inr _=>(rawTopOriginalRtot432 N M G*ᵥrawTopNativeGaugeRealField432 (hNM:=hNM) q) (.inr (y,c)):=by
  cases i with
  | inl u=>
    rcases u with ⟨r,j⟩
    unfold rawTopNativeBlockGauge432
    dsimp only
    rw [rawTopNativeRtotFineAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
    unfold rawTopNativeGaugeRealField432
    rw [rawTopNativeGaugeComplexRead432,rawTopNativeBlochCellRoot432 L step.hL hNM y r,rawTopNativeBlochRootAdvance432 L step.hL hNM,
      rawTopNativeGaugeComplexRootRead432]
    have h:(fun k=>rawTopBlochShift432 (fun i=>((r i).val:ℤ)-C) j 1 k+C)=
        rawTopBlochShift432 (rawTopBlochCellEmbed432 r) j 1:=by funext k; unfold rawTopBlochShift432 rawTopBlochCellEmbed432;ring
    rw [h]
    simp [Complex.sub_re]
  | inr u=>
    unfold rawTopNativeBlockGauge432
    dsimp only
    rw [rawTopNativeRtotFrameAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
    unfold rawTopNativeGaugeAverage432 rawTopNativeGaugeRealField432
    have h:∀d:D,rawTopOriginalCenterSample432 G y d=T.member d:=by
      intro d
      unfold rawTopOriginalCenterSample432
      exact hMember (y,0) d
    dsimp only
    simp_rw [h]
    change (-(Fintype.card D:ℂ)⁻¹*∑d:D,rawTopBlochShiftedCell432 L step.hL (q c) (rawTopNativeBlockActualOffset432 T d) (E y)).re=
      -((∑d:D,(rawTopNativeGaugeComplexField432 (hNM:=hNM) q (endSigned (root y) (canonicalRoute (T.lift (T.member d)))) c).re)/(Fintype.card D:ℝ))
    simp_rw [rawTopNativeGaugeComplexRootRead432]
    let w:=fun d:D=>rawTopBlochShiftedCell432 L step.hL (q c) (rawTopNativeBlockActualOffset432 T d) (E y)
    change (-(Fintype.card D:ℂ)⁻¹*∑d:D,w d).re=-((∑d:D,(w d).re)/(Fintype.card D:ℝ))
    have hc:-(Fintype.card D:ℂ)⁻¹=((-(Fintype.card D:ℝ)⁻¹:ℝ):ℂ):=by
      rw [Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_natCast]
    rw [hc]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,div_eq_mul_inv]
    <;> ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeBlockPhysical432
