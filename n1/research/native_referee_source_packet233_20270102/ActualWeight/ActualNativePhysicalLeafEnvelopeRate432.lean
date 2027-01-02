import ActualOldNativeBandCommonJetAdapter432
import ActualOldNativeBareFixedRadiusBudget432
import ActualOldNativeSmoothCorrectorCommonJetBudget432
import ActualNativeStructuralZeroMask432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

/-- The actual finite H/T/D common coefficient envelope is identical
under stronger exponential weight, including its geometric support mask. -/
theorem actualNativePhysicalBareEnvelopeRate432(A:Op n)(r:ℕ)(rm:Link n→List Read)(stride:ℕ)(a ν p q s:ℝ)
    (hp:0≤p)(hq:0≤q)(hs:0≤s):
    let P:=actualOldNativeBareFixedRadiusEnvelope432 A r rm stride a p q s hp hq hs
    let Q:=actualOldNativeBareFixedRadiusEnvelope432 A r rm stride (a+ν) p q s hp hq hs
    ∀i j (k:Unit) c d,P.e0 i j k c d=Q.e0 i j k c d ∧
      P.e1 i j k c d=Q.e1 i j k c d ∧ P.e2 i j k c d=Q.e2 i j k c d:=by
  intro P Q i j k c d
  exact ⟨rfl,rfl,rfl⟩

theorem actualNativePhysicalSmoothEnvelopeRate432(L:ℕ)(hL:0<L)(hn:n=L*m)(cut:NativeSite n)
    (rm:Link n→List Read)(a ν K:ℝ)(hK:0≤K):
    let A:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a
    let B:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm (a+ν)
    let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK (fun _ _ p=>(actualOldNativeSmoothPathRoute432 L p).length)
    let Q:=actualNativeFlatScalarWordJetEnvelope432 B K hK (fun _ _ p=>(actualOldNativeSmoothPathRoute432 L p).length)
    ∀i j (p:ActualOldNativeSmoothPathChoice432 L) c d,P.e0 i j p c d=Q.e0 i j p c d ∧
      P.e1 i j p c d=Q.e1 i j p c d ∧ P.e2 i j p c d=Q.e2 i j p c d:=by
  intro A B P Q i j p c d
  exact ⟨rfl,rfl,rfl⟩

theorem actualNativePhysicalCorrectorEnvelopeRate432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)(ζ:ℂ)
    (cut:NativeSite n)(rm:Link n→List Read)(a ν K:ℝ)(hK:0≤K):
    let A:=actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm a
    let B:=actualOldNativeCompressionCorrector432 W L hW hL hn ζ (fun _=>1) cut rm (a+ν)
    let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
    let Q:=actualNativeFlatScalarWordJetEnvelope432 B K hK (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
    ∀i j (p:LiftVector) c d,P.e0 i j p c d=Q.e0 i j p c d ∧
      P.e1 i j p c d=Q.e1 i j p c d ∧ P.e2 i j p c d=Q.e2 i j p c d:=by
  intro A B P Q i j p c d
  exact ⟨rfl,rfl,rfl⟩

/-- The band error's common envelope explicitly divides its already
weighted numerator by the same original path weight: exact cancellation. -/
theorem actualNativePhysicalBandErrorEnvelopeRate432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(η K ηprice Kprice:ℝ)(hη:0<ηprice)(hK:0<Kprice)
    (rm:Link n→List Read)(stride:ℕ)(a ν:ℝ)(i j:ActualOldNativeSpinSite432 n)
    (p:ActualOldNativeTwoBandPaths432×Fin 4)(c d:Fin 3):
    (actualOldNativeBandErrorCommonEnvelope432 F cut η K ηprice Kprice hη hK rm stride a).value i j p c d=
    (actualOldNativeBandErrorCommonEnvelope432 F cut η K ηprice Kprice hη hK rm stride (a+ν)).value i j p c d:=by
  unfold actualOldNativeBandErrorCommonEnvelope432
  dsimp only
  by_cases h:endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1
  · rw [if_pos h,if_pos h]
    unfold actualOldNativeBandErrorEnvelope432 actualOldNativeBandError432
    dsimp only
    field_simp [Real.exp_ne_zero]
  · simp [h]

/-- The transport envelope retains one extra exp moment after division:
under nonnegative rate increment it is monotone, not invariant. -/
theorem actualNativePhysicalBandTransportEnvelopeRateMono432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(Kprice:ℝ)(hK:0≤Kprice)(rm:Link n→List Read)(stride:ℕ)(a ν:ℝ)(hν:0≤ν)
    (i j:ActualOldNativeSpinSite432 n)(p:ActualOldNativeBandPath432)(c d:Fin 3):
    (actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hK rm stride a).value i j p c d≤
    (actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hK rm stride (a+ν)).value i j p c d:=by
  unfold actualOldNativeBandTransportCommonEnvelope432
  dsimp only
  by_cases h:endSigned i.1 (actualOldNativeBandRoute432 p)=j.1
  · rw [if_pos h,if_pos h]
    unfold actualOldNativeBandFourierMoment432 actualOldNativeBandTransport432
    dsimp only
    let l:ℝ:=(stride:ℝ)*(actualOldNativeBandRoute432 p).length
    let c₀:=Kprice*‖F p.1 i.2 j.2‖*(1+(actualOldNativeBandRoute432 p).length)^2/24
    have he(b:ℝ):Kprice*(‖F p.1 i.2 j.2‖*(1+(actualOldNativeBandRoute432 p).length)^2*
      Real.exp (2*b*stride*(actualOldNativeBandRoute432 p).length))/24/
      Real.exp (b*stride*(actualOldNativeBandRoute432 p).length)=c₀*Real.exp (b*l):=by
      dsimp [c₀,l]
      rw [show 2*b*(stride:ℝ)*(actualOldNativeBandRoute432 p).length=
        b*stride*(actualOldNativeBandRoute432 p).length+b*stride*(actualOldNativeBandRoute432 p).length by ring,Real.exp_add]
      field_simp [Real.exp_ne_zero]
    rw [he a,he (a+ν)]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [c₀];positivity)
    apply Real.exp_le_exp.mpr
    have hl:0≤l:=by dsimp [l];positivity
    nlinarith
  · simp [h]

theorem actualNativePhysicalBandErrorJetEnvelopeRate432(F:LiftVector→Fin 4→Fin 4→ℂ)(B C:ℝ)(hB:0<B)(hC:0<C)
    (cut:NativeSite n)(η K:ℝ)(hη:0<η)(hK:0<K)(rm:Link n→List Read)(stride:ℕ)(a ν:ℝ):
    let P:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a
    let Q:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride (a+ν)
    ∀i j (p:ActualOldNativeTwoBandPaths432×Fin 4) c d,P.e0 i j p c d=Q.e0 i j p c d∧
      P.e1 i j p c d=Q.e1 i j p c d∧P.e2 i j p c d=Q.e2 i j p c d:=by
  intro P Q i j p c d
  exact ⟨actualNativePhysicalBandErrorEnvelopeRate432 F cut η K η K hη hK rm stride a ν i j p c d,
    actualNativePhysicalBandErrorEnvelopeRate432 F cut η K 1 (8*(B+C+B^2)) (by norm_num) (by positivity) rm stride a ν i j p c d,
    actualNativePhysicalBandErrorEnvelopeRate432 F cut η K 1 (8*(B+C+B^2)) (by norm_num) (by positivity) rm stride a ν i j p c d⟩

theorem actualNativePhysicalBandTransportJetEnvelopeRateMono432(F:LiftVector→Fin 4→Fin 4→ℂ)(B C:ℝ)(hB:0<B)(hC:0<C)
    (cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a ν:ℝ)(hν:0≤ν):
    let P:=actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride a
    let Q:=actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride (a+ν)
    ∀i j (p:ActualOldNativeBandPath432) c d,P.e0 i j p c d≤Q.e0 i j p c d∧
      P.e1 i j p c d≤Q.e1 i j p c d∧P.e2 i j p c d≤Q.e2 i j p c d:=by
  intro P Q i j p c d
  exact ⟨actualNativePhysicalBandTransportEnvelopeRateMono432 F cut 1 (by norm_num) rm stride a ν hν i j p c d,
    actualNativePhysicalBandTransportEnvelopeRateMono432 F cut (8*(B+C+B^2)) (by positivity) rm stride a ν hν i j p c d,
    actualNativePhysicalBandTransportEnvelopeRateMono432 F cut (8*(B+C+B^2)) (by positivity) rm stride a ν hν i j p c d⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareEnvelopeRate432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalSmoothEnvelopeRate432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCorrectorEnvelopeRate432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandErrorJetEnvelopeRate432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandTransportJetEnvelopeRateMono432
