import ActualNativeResidualRawMaskFromPhysicalField432
import ActualNativeResidualCompensatorExponentialPrice432
import ActualNativeStrengthenedLeafJetBudget432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
variable (F:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config n)(rm:Link n→List Read)(a ν δ K:ℝ)
local notation "Res" => actualOldNativeCompressionGroupedResidual432 F L hL hn U rm a

/-- Actual residue uses one positive common envelope: original raw
mask plus the genuine flat compensating route on the same occurrence.
No signed cancellation is used for this finite price. -/
theorem actualNativeResidualFullMaskedCommonBudget432
    (ha:0<a)(hν:0≤ν)(hδ:0<δ)(hK:0≤K)
    (u:∀i j,F.raw.Path i j→ℕ)(v:∀i j,F.flat.Path i j→ℕ)
    (hRaw:∀i j p,F.raw.weight i j p=Real.exp (a*(u i j p:ℝ)))
    (hFlat:∀i j p,F.flat.weight i j p=Real.exp (a*(v i j p:ℝ)))
    (hSame:∀i j p,F.raw.weight i j p=F.flat.weight i j (F.shape i j p))
    (hDom:ActualNativePhysicalWeightDominatesLift432 F.flat a)
    (P:ActualNativeCommonPathJetEnvelope432 F.raw)(b:ActualNativeJetTriple432)(c:ℝ≥0∞)
    (hb:ActualNativePathJetBudgetTriple432
      (actualNativeStrengthenedWeight432 F.raw (fun i j p=>(u i j p:ℝ)) (a+2*ν+δ))
      (actualNativeStrengthenedCommonEnvelope432 F.raw P (fun i j p=>(u i j p:ℝ)) (a+2*ν+δ)) b)
    (hc:ActualNativePathBudget432
      (actualNativePathEnvelopePriceBank432 (actualNativeStrengthenedWeight432 F.flat (fun i j p=>(v i j p:ℝ)) (a+2*ν+δ))
        (fun i j p c d=>‖F.flat.coeff i j p c d‖)) c):
    let ok:=fun i j p=>(canonicalRoute (F.raw.lift i j p)).length≤u i j p
    let Q:=actualNativeStructuralMaskedEnvelope432 F.raw P ok
    let E:=actualOldNativeGroupedResidualEnvelope432 F L hL hn U rm a Q K hK
    let ell:=fun i j p=>(u i j p:ℝ)+(canonicalRoute (F.raw.lift i j p)).length
    let R:=actualNativeStrengthenedWeight432 Res ell ν
    let C0:=ENNReal.ofReal ((1+2/δ)^2)*(9*c)
    let C1:=ENNReal.ofReal (K*(1+2/δ)^2)*(9*c)
    ActualNativePathJetBudgetTriple432 R (actualNativeStrengthenedCommonEnvelope432 Res E ell ν)
      (C0+b.1,C1+b.2.1,C1+b.2.2):=by
  intro ok Q E ell R C0 C1
  let S:=actualOldNativeGroupedCompensatorEnvelope432 F L hL hn U rm a K hK
  let S1:=actualOldNativeGroupedCompensatorEnvelope432 F L hL hn U rm a 1 (by norm_num)
  let T:=actualOldNativeGroupedRawEnvelope432 F L hL hn U rm a Q
  have hR0:=actualNativeResidualMaskedComponentPrice432 F L hL hn U rm a ν δ ha.le hν hδ.le u P.e0 P.pos0 b.1 hb.value
  have hR1:=actualNativeResidualMaskedComponentPrice432 F L hL hn U rm a ν δ ha.le hν hδ.le u P.e1 P.pos1 b.2.1 hb.first
  have hR2:=actualNativeResidualMaskedComponentPrice432 F L hL hn U rm a ν δ ha.le hν hδ.le u P.e2 P.pos2 b.2.2 hb.second
  have hC1:=actualNativeResidualCompensatorExponentialPrice432 F L hL hn U rm a ν δ K ha hν hδ hK u v hRaw hFlat hSame hDom c hc
  have hC2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 R S.e2) C1:=hC1
  have hC0':ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 R S1.e1) C0:=by
    have hh:=actualNativeResidualCompensatorExponentialPrice432 F L hL hn U rm a ν δ 1 ha hν hδ (by norm_num) u v hRaw hFlat hSame hDom c hc
    change ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualNativeStrengthenedWeight432 Res ell ν) (actualOldNativeGroupedCompensatorEnvelope432 F L hL hn U rm a 1 (by norm_num)).e1)
      (ENNReal.ofReal ((1+2/δ)^2)*(9*c))
    rw [one_mul] at hh
    exact hh
  have hC0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 R S.e0) C0:=by
    apply actualNativeEnvelopePriceMono432 R S.e0 S1.e1 S.pos0 _ C0 hC0'
    intro i j p c d
    change (∑t:Fin 3,‖F.flat.coeff i j (F.shape i j p) c t‖)≤1*(1+((canonicalRoute (F.raw.lift i j p)).length:ℝ))^2*(∑t:Fin 3,‖F.flat.coeff i j (F.shape i j p) c t‖)
    rw [one_mul]
    exact le_mul_of_one_le_left (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (by nlinarith [show 0≤((canonicalRoute (F.raw.lift i j p)).length:ℝ) by positivity])
  exact ⟨actualNativePathEnvelopeAddBudget432 R S.e0 T.e0 C0 b.1 hC0 hR0,
    actualNativePathEnvelopeAddBudget432 R S.e1 T.e1 C1 b.2.1 hC1 hR1,
    actualNativePathEnvelopeAddBudget432 R S.e2 T.e2 C1 b.2.2 hC2 hR2⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeResidualFullMaskedCommonBudget432
