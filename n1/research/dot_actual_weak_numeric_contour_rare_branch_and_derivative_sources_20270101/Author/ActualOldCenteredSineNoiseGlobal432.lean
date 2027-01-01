import ActualOldCenteredSineNoiseLocal432

/-! Global bound is only on the zero-extended flat comparison
cochain, never on the actual exterior raw field. Literal full
rootedBond mean has <=5K delta for any fixed physical patch
length bank. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCurvatureChord851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldFrameResponseGlobalBound432{n:ℕ}[NeZero n]{J:Type}[Fintype J]
    (site:I→Site n)(path:I→I→J→List Step)(w:J→ℝ)(hw:∀o,0≤w o)(hW:∑o,w o=1)
    (A:Cochain n)(δ:ℝ)(hδ:0≤δ)(hA:∀e,|A e|≤δ)(K:ℕ)
    (hP:∀i j o,(path i j o).length≤K)(i:I):
    |frameResponse site path w A i|≤(K:ℝ)*δ:=by
  have hcard:0<(Fintype.card I:ℝ):=by exact_mod_cast Fintype.card_pos
  unfold frameResponse
  rw [abs_div,abs_neg,abs_of_nonneg hcard.le]
  apply (div_le_iff₀ hcard).2
  calc
    _≤∑j:I,∑o:J,|w o*sumSigned A (site i) (path i j o)|:=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        (fun j _=>Finset.abs_sum_le_sum_abs _ _))
    _≤∑j:I,∑o:J,w o*((K:ℝ)*δ):=by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro o _
      rw [abs_mul,abs_of_nonneg (hw o)]
      exact mul_le_mul_of_nonneg_left ((actualOldNativeSignedLinearBound432 A δ hδ hA _
        _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hP i j o) hδ)) (hw o)
    _=(K:ℝ)*δ*(Fintype.card I:ℝ):=by
      simp [←Finset.sum_mul,hW,Finset.sum_const,nsmul_eq_mul,mul_comm,mul_assoc]

theorem actualOldRootedRecordGlobalBound432
    (step:ActualOrdinaryHistoryStep)(D:ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J)
    (A:Cochain N.val)(δ:ℝ)(hδ:0≤δ)(hA:∀e,|A e|≤δ)(K:ℕ)
    (hL:step.L≤K)
    (hPL:∀i j o,((actualOrderedFrameTable D.rootL D.lift D.σL).pair i j o).length≤K)
    (hPR:∀i j o,((actualOrderedFrameTable D.rootR D.lift D.σR).pair i j o).length≤K):
    |actualFirstRecordRootedBondLinear432 D A|≤5*(K:ℝ)*δ:=by
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let CL:=actualOrderedFrameRouteCertificate D.rootL D.lift D.σL
  let CR:=actualOrderedFrameRouteCertificate D.rootR D.lift D.σR
  have hbL:=actualOldFrameResponseGlobalBound432 WL.site WL.pair WL.weight
    (by intro o;norm_num [WL,actualOrderedFrameTable]) CL.weightNormalized A δ hδ hA K hPL
  have hbR:=actualOldFrameResponseGlobalBound432 WR.site WR.pair WR.weight
    (by intro o;norm_num [WR,actualOrderedFrameTable]) CR.weightNormalized A δ hδ hA K hPR
  have hw:(∑d:ActualFirstVariableOffsetChoice step.L step.J,(1:ℝ)/(step.L:ℝ)^(4*step.J))=1:=
    actualFirstRecordOffsetWeight432 step.hL
  unfold actualFirstRecordRootedBondLinear432 rootedBond
  calc
    _≤∑d:ActualFirstVariableOffsetChoice step.L step.J,
      |(1/(step.L:ℝ)^(4*step.J))*
      ((frameResponse WL.site WL.pair WL.weight A (D.member d)-frameResponse WL.site WL.pair WL.weight A D.r0)+
      sumSigned A (WL.site (D.member d)) (List.replicate step.L (.inl D.axis))-
      (frameResponse WR.site WR.pair WR.weight A (D.member d)-frameResponse WR.site WR.pair WR.weight A D.r0))|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑d:ActualFirstVariableOffsetChoice step.L step.J,(1/(step.L:ℝ)^(4*step.J))*(5*(K:ℝ)*δ):=by
      apply Finset.sum_le_sum
      intro d _
      rw [abs_mul,abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hs:=actualOldNativeSignedLinearBound432 A δ hδ hA (WL.site (D.member d))
        (List.replicate step.L (.inl D.axis))
      simp only [List.length_replicate] at hs
      have hs':|sumSigned A (WL.site (D.member d)) (List.replicate step.L (.inl D.axis))|≤(K:ℝ)*δ:=
        hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hδ)
      apply abs_le.mpr
      constructor <;> linarith [(abs_le.mp (hbL (D.member d))).1,(abs_le.mp (hbL (D.member d))).2,
        (abs_le.mp (hbL D.r0)).1,(abs_le.mp (hbL D.r0)).2,
        (abs_le.mp (hbR (D.member d))).1,(abs_le.mp (hbR (D.member d))).2,
        (abs_le.mp (hbR D.r0)).1,(abs_le.mp (hbR D.r0)).2,(abs_le.mp hs').1,(abs_le.mp hs').2]
    _=_:=by rw [←Finset.sum_mul,hw,one_mul]

variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "P" => T.sites actualFirstIdentityChannel432
variable (cutC:Paper.Lattice M)
variable (U:Config N.val)(W:Config M.val)(Fweak:Finset (Link N.val))(Cweak:Finset (Link M.val))
local notation "Af" => actualOldCenteredFineSine432 step.L cutF U Fweak
local notation "Bc" => actualOldCenteredCoarseSine432 cutC W Cweak
local notation "data" => actualOldCenteredSharedStationaryData432 T cutC

theorem actualOldCenteredSineNoiseGlobalBound432(e:Link M.val)(c:Fin 3)
    (K:ℕ)(δ:ℝ)(hδ:0≤δ)(hL:step.L≤K)
    (hFweak:∀f∈Fweak,chord (U f)≤δ)(hCweak:∀f∈Cweak,chord (W f)≤δ)
    (hinj:Function.Injective P.lift)
    (hPL:∀i j o,((actualOrderedFrameTable (T.bond actualFirstIdentityChannel432 e).rootL
      (T.bond actualFirstIdentityChannel432 e).lift
      (T.bond actualFirstIdentityChannel432 e).σL).pair i j o).length≤K)
    (hPR:∀i j o,((actualOrderedFrameTable (T.bond actualFirstIdentityChannel432 e).rootR
      (T.bond actualFirstIdentityChannel432 e).lift
      (T.bond actualFirstIdentityChannel432 e).σR).pair i j o).length≤K):
    |actualOrdinaryStationaryNoise1 step data cutF Af Bc
      ((actualCenteredCoarseCoord M cutC (siteEquiv M cutC e.1),e.2),c)|≤(1+5*(K:ℝ))*δ:=by
  unfold actualOrdinaryStationaryNoise1
  simp only [Pi.sub_apply]
  rw [actualOldCenteredCoarseSineNativeRead432,actualOldCenteredStationaryRecordQ1Eq432 T cutC hinj Af]
  have hA:∀f:Link N.val,|actualOrdinaryNativeStationaryPotential step.L cutF Af (f,c)|≤δ:=by
    intro f
    rw [actualOldCenteredFineSineNativeRead432]
    exact actualOldSineZeroBound432 U Fweak δ hδ hFweak f c
  have hQ:=actualOldRootedRecordGlobalBound432 step (T.bond actualFirstIdentityChannel432 e)
    (fun f=>actualOrdinaryNativeStationaryPotential step.L cutF Af (f,c)) δ hδ hA K hL hPL hPR
  exact (abs_sub _ _).trans (by linarith [actualOldSineZeroBound432 W Cweak δ hδ hCweak e c,hQ])

end
end Step17Source.Occupied.Marked
