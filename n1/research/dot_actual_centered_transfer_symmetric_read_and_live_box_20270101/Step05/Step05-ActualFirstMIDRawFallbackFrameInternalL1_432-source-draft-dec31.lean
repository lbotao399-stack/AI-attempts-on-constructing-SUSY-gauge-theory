import ActualOldRawFallbackFrameInternalL1_432
import Step05ActualFirstRawMIDTaggedPredictor432
import Step05ActualFirstMIDRawSharedProtectedFrameL1_432
import Step05ActualFirstMIDRawSharedInternalEdgeEquiv432
import Step05ActualFirstMIDRawSharedPairTotalL1_432
import Step05ActualFirstMIDRawPatchFaceBoxPrice432

/-! Exact first MID specialization of the old one-grid geometric proof. Only the genuine actual first lifted site table T and its raw predictor geometry are used; no old numerical copied table is supplied. Source-only, unreplayed. -/
/-! Actual raw selected fallback axial frame compared to common
physical gauge g. Frame extension outside the actual finite
patch is immaterial: every priced pair/eligibility edge has
true endpoints inside. Own actual eligible tag pays its
physical internal edge sum; no reselect/fictitious weak fit.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualReplicaParent851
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
variable (p:ℕ)(eP:It≃ActualOldFramePatchIndex432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=Lift i)

/-- Auxiliary extension of actual selected frame only for
expressing true physical transported links. Values outside
the original patch will never be used in pair/edge price. -/
def actualFirstMIDRawFramePatchExtension432(U:Config N.val)(a:Site M.val→TagA)(y:Site M.val)
    (x:Site N.val):SU2:=by
  classical
  exact if h:∃i:It,G.site y i=x then rawSelectedFrame432 G U a y (Classical.choose h)
    else 1

theorem actualFirstMIDRawFramePatchExtensionRead432(U:Config N.val)(a:Site M.val→TagA)(y:Site M.val)
    (hSite:Function.Injective (G.site y))(i:It):
    actualFirstMIDRawFramePatchExtension432 T axialDecode member decode δF δQ Cn U a y (G.site y i)=
      rawSelectedFrame432 G U a y i:=by
  classical
  let he:∃j:It,G.site y j=G.site y i:=⟨i,rfl⟩
  unfold actualFirstMIDRawFramePatchExtension432
  rw [dif_pos he]
  rw [hSite (Classical.choose_spec he)]

/-- Literal all actual internal rectangle edge sum of the
extended selected axial frame is exactly its original RawGeo
eligibility sum, when the original failed branch selected
this very eligible tag. -/
theorem actualFirstMIDRawFallbackEligibleInternalChord432
    (U:Config N.val)(a:Site M.val→TagA)(y:Site M.val)
    (hSite:Function.Injective (G.site y))
    (hFail:¬rawSiteOK432 G U y)(hElig:rawSiteEligible432 G U y (a y)):
    let h:=actualFirstMIDRawFramePatchExtension432 T axialDecode member decode δF δQ Cn U a y
    actualOldRawSharedInternalChord432 (step:=step)(hNM:=hNM) p (gaugeFrame h U) y≤
      Cn*(∑f:ActualOldRawPatchFace432 Lift,chord
        (XuGap.ActualU1GaugeAdmissionU01.plaquetteGroup U (G.face y f).1
          (G.face y f).2.1 (G.face y f).2.2)):=by
  classical
  intro h
  let e:=actualFirstMIDRawSharedInternalEdgeEquiv432 T p eP hLift
  unfold actualOldRawSharedInternalChord432
  rw [←Fintype.sum_prod_type]
  have hsum:(∑q:ActualOldFramePatchIndex432 p×Fin 4,
    actualOldRectInternalPrice432 p
      (fun x i=>chord (gaugeFrame h U (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p x,i)))
        q.1 q.2)=
    ∑q:ActualOldRectInternalEdgeIndex432 p,
      chord (gaugeFrame h U (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p q.val.1,q.val.2)):=by
      unfold actualOldRectInternalPrice432
      exact (Fintype.sum_subtype _ _).symm
  rw [hsum,←e.sum_comp]
  unfold rawSiteEligible432 at hElig
  refine (le_of_eq ?_).trans hElig
  apply Finset.sum_congr rfl
  intro q _
  have hx:actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p (eP q.val.1)=G.site y q.val.1:=by
    unfold actualOldFramePatchSite432
    rw [hLift]
    rfl
  have hz:advance (G.site y q.val.1) q.val.2.2=G.site y q.val.2.1:=by
    have he:=actualOldRectInternalEdgePhysicalEnd432 (p:=p) (fineCenter step.L step.hL hNM y) (e q)
    have herr:=congrArg (fun x=>actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p x)
      (show actualOldRectInternalEdgeEnd432 p (e q)=eP q.val.2.1 by
        apply actualOldFramePatchOffsetInjective432 p
        rw [actualOldRectInternalEdgeEndLift432,hLift,hLift]
        exact q.property.symm)
    rw [herr,hx] at he
    simpa [actualOldFramePatchSite432,hLift,actualFirstRawMIDTaggedGeometry432] using he.symm
  change chord (gaugeFrame h U (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p
    (eP q.val.1),q.val.2.2))=_
  rw [hx]
  unfold gaugeFrame
  rw [hz]
  simp only [h,actualFirstMIDRawFramePatchExtensionRead432 T axialDecode member decode δF δQ Cn U a y hSite,
    rawSelectedFrame432,hFail,if_false]
  rfl

/-- Actual arbitrary fallback frame common left comparison
on its own genuine eligibility. Pair incidence gives factor
p after exact p^4 patch normalization. -/
theorem actualFirstMIDRawFallbackFrameInternalL1_432
    (hp:0<p)(U:Config N.val)(a:Site M.val→TagA)(y:Site M.val)(g:Site N.val→SU2)
    (hSite:Function.Injective (G.site y))
    (hFail:¬rawSiteOK432 G U y)(hElig:rawSiteEligible432 G U y (a y)):
    ∃c:SU2,∑i:It,chord (c⁻¹*rawSelectedFrame432 G U a y i*(g (G.site y i))⁻¹)≤
      (p:ℝ)*(Cn*(∑f:ActualOldRawPatchFace432 Lift,chord
        (XuGap.ActualU1GaugeAdmissionU01.plaquetteGroup U (G.face y f).1
          (G.face y f).2.1 (G.face y f).2.2))+
        actualOldRawSharedInternalChord432 (step:=step)(hNM:=hNM) p (gaugeFrame g U) y):=by
  let h:=actualFirstMIDRawFramePatchExtension432 T axialDecode member decode δF δQ Cn U a y
  let w:=actualOldUniformReference432 FrameOrder
  obtain ⟨c,hc⟩:=actualOldFallbackTwoFrameL1_432 (rawPair432 G U y) w
    (actualOldUniformReferenceNonneg432 FrameOrder) (actualOldUniformReferenceUnit432 FrameOrder)
    (rawSelectedFrame432 G U a y) (fun i=>g (G.site y i))
  have hh:∀i j o,rawPair432 G (gaugeFrame h U) y i j o=
      rawSelectedFrame432 G U a y i*rawPair432 G U y i j o*(rawSelectedFrame432 G U a y j)⁻¹:=by
    intro i j o
    rw [actualFirstMIDRawSharedPairGauge432 T axialDecode member decode δF δQ Cn]
    simp only [h,actualFirstMIDRawFramePatchExtensionRead432 T axialDecode member decode δF δQ Cn U a y hSite]
  have hg:∀i j o,rawPair432 G (gaugeFrame g U) y i j o=
      g (G.site y i)*rawPair432 G U y i j o*(g (G.site y j))⁻¹:=
    actualFirstMIDRawSharedPairGauge432 T axialDecode member decode δF δQ Cn U g y
  simp_rw [←hh,←hg] at hc
  have hpair:=actualFirstMIDRawSharedPairTotalL1_432 T axialDecode member decode δF δQ Cn p eP hLift
    (gaugeFrame h U) y
  have gpair:=actualFirstMIDRawSharedPairTotalL1_432 T axialDecode member decode δF δQ Cn p eP hLift
    (gaugeFrame g U) y
  have helig:=actualFirstMIDRawFallbackEligibleInternalChord432 T axialDecode member decode δF δQ Cn
    p eP hLift U a y hSite hFail hElig
  dsimp only at helig
  have hp':0<(p:ℝ):=by exact_mod_cast hp
  have hcard:Fintype.card It=p^4:=by rw [Fintype.card_congr eP];simp [ActualOldFramePatchIndex432,Fintype.card_fun]
  refine ⟨c,hc.trans ?_⟩
  have hx:=add_le_add (hpair.trans (mul_le_mul_of_nonneg_left helig (by positivity))) gpair
  refine (mul_le_mul_of_nonneg_left hx (show 0≤(Fintype.card It:ℝ)⁻¹ by positivity)).trans_eq ?_
  rw [hcard,Nat.cast_pow]
  field_simp [hp'.ne']
  <;> ring

end Step17Source.Occupied.Marked
