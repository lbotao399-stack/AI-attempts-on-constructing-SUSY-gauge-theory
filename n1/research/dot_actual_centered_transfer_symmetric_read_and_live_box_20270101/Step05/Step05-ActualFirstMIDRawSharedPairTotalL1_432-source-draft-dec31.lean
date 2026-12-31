import ActualOldRawSharedPairTotalL1_432
import Step05ActualFirstRawMIDTaggedPredictor432
import Step05ActualFirstMIDRawSharedProtectedFrameL1_432
import Step05ActualFirstMIDRawSharedInternalEdgeEquiv432

/-! Exact first MID specialization of the old one-grid geometric proof. Only the genuine actual first lifted site table T and its raw predictor geometry are used; no old numerical copied table is supplied. Source-only, unreplayed. -/
/-! Same actual RawGeo patch after true rectangular member
bijection. Positive internal edge sum pays all ordered pair
chords in any physical field with fixed p^5 incidence;
actual 24 orders normalized once. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualReplicaParent851 XuGap.ActualRepairedGaugeFrame851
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


theorem actualFirstMIDRawSharedPairRectRead432(U:Config N.val)(y:Site M.val)(i j:It)(o:FrameOrder):
    rawPair432 G U y i j o=signedTransport U
      (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p (eP i))
      (actualOldFramePatchPath432 p o (eP i) (eP j)):=by
  unfold rawPair432 actualOldFramePatchSite432 actualOldFramePatchPath432
  rw [hLift,hLift]
  rfl

theorem actualFirstMIDRawSharedPairTotalL1_432(U:Config N.val)(y:Site M.val):
    actualOldPairChordTotal432 (rawPair432 G U y) (actualOldUniformReference432 FrameOrder)≤
      (p:ℝ)^5*actualOldRawSharedInternalChord432 (step:=step)(hNM:=hNM) p U y:=by
  classical
  unfold actualOldPairChordTotal432
  simp_rw [actualFirstMIDRawSharedPairRectRead432 T axialDecode member decode δF δQ Cn p eP hLift]
  rw [Finset.sum_comm]
  have hswap: (∑j:It,∑i:It,∑o:FrameOrder,
      actualOldUniformReference432 FrameOrder o *
      chord (signedTransport U (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p (eP i))
        (actualOldFramePatchPath432 p o (eP i) (eP j))))=
    ∑o:FrameOrder,actualOldUniformReference432 FrameOrder o*
      ∑i:It,∑j:It,chord (signedTransport U
        (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p (eP i))
          (actualOldFramePatchPath432 p o (eP i) (eP j))) :=by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  rw [hswap]
  calc
    _≤∑o:FrameOrder,actualOldUniformReference432 FrameOrder o*
        ((p:ℝ)^5*actualOldRawSharedInternalChord432 (step:=step)(hNM:=hNM) p U y):=by
      apply Finset.sum_le_sum
      intro o _
      apply mul_le_mul_of_nonneg_left _ (actualOldUniformReferenceNonneg432 _ _)
      simp_rw [eP.sum_comp]
      exact actualOldNativeRectPairChordTotal432 U (fineCenter step.L step.hL hNM y) p o
    _=_:=by rw [←Finset.sum_mul,actualOldUniformReferenceUnit432,one_mul]

/-- Protected selected frame real (10.2) + actual p^5 pair
incidence. The only side price is the true common-gauge
internal link chord total in this patch. -/
theorem actualFirstMIDRawSharedProtectedFrameInternalL1_432
    (hp:0<p)(U:Config N.val)(g:Site N.val→SU2)(a:Site M.val→TagA)(y:Site M.val)
    (hOK:rawSiteOK432 G U y):
    ∃c:SU2,∑i:It,chord (c⁻¹*rawSelectedFrame432 G U a y i*(g (G.site y i))⁻¹)≤
      64*(p:ℝ)*actualOldRawSharedInternalChord432 (step:=step)(hNM:=hNM) p (gaugeFrame g U) y:=by
  obtain ⟨c,hc⟩:=actualFirstMIDRawSharedProtectedFrameL1_432 T axialDecode member decode δF δQ Cn U g a y hOK
  refine ⟨c,hc.trans ?_⟩
  have hpair:=actualFirstMIDRawSharedPairTotalL1_432 T axialDecode member decode δF δQ Cn p eP hLift (gaugeFrame g U) y
  have hcard:Fintype.card It=p^4:=by rw [Fintype.card_congr eP]; simp [ActualOldFramePatchIndex432,Fintype.card_fun]
  calc
    _≤64*((Fintype.card It:ℝ)⁻¹*((p:ℝ)^5*actualOldRawSharedInternalChord432 (step:=step)(hNM:=hNM) p (gaugeFrame g U) y)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpair (by positivity)) (by norm_num)
    _=_:=by rw [hcard,Nat.cast_pow];field_simp [show (p:ℝ)≠0 by exact_mod_cast hp.ne'];ring

end Step17Source.Occupied.Marked
