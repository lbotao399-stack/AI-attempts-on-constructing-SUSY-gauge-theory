import ActualNativeWeightedShortLongBudget432
import ActualNativeShapeWeightedPriceCompare432
import ActualOldNativeGroupedResidualCommonField432
import ActualNativePhysicalWeightDominatesLift432
import ActualNativePhysicalResidualReach432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

/-- Pay the actual added compensating canonical route and its quadratic
jet price from a common extra exponential margin on the flat raw bank. -/
theorem actualNativeResidualCompPointReserve432(a ν δ l L w K b:ℝ)
    (ha:0≤a)(hν:0≤ν)(hδ:0<δ)(hl:0≤l)(hL:l≤L)(hw:0≤w)(hK:0≤K)(hb:0≤b):
    w*Real.exp (a*l)*Real.exp (ν*(L+l))*(K*(1+l)^2*b)≤
      (K*(1+2/δ)^2)*(w*Real.exp ((a+2*ν+δ)*L)*b):=by
  have hp:=actualNativeSquaredLengthExponentialReserve432 δ l hδ hl
  have he:Real.exp (a*l+ν*(L+l)+δ*l)≤Real.exp ((a+2*ν+δ)*L):=by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hL),mul_nonneg hν (sub_nonneg.mpr hL),mul_nonneg hδ.le (sub_nonneg.mpr hL)]
  calc
    _≤w*Real.exp (a*l)*Real.exp (ν*(L+l))*(K*((1+2/δ)^2*Real.exp (δ*l))*b):=by gcongr
    _=(K*(1+2/δ)^2)*(w*Real.exp (a*l+ν*(L+l)+δ*l)*b):=by rw [Real.exp_add,Real.exp_add];ring
    _≤_:=by gcongr

variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
variable (F:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config n)(rm:Link n→List Read)(a ν δ K:ℝ)
local notation "Res" => actualOldNativeCompressionGroupedResidual432 F L hL hn U rm a
local notation "Comp" => ActualOldNativeSpinCompression432 n m

/-- Exact fixed-equivalence pullback of the original flat all-color
coefficient price. All nonzero canonical route bounds refer to the
same physical occurrence length; zero coefficients need no bound. -/
theorem actualNativeResidualCompensatorExponentialPrice432
    (ha:0<a)(hν:0≤ν)(hδ:0<δ)(hK:0≤K)
    (u:∀i j,F.raw.Path i j→ℕ)(v:∀i j,F.flat.Path i j→ℕ)
    (hRaw:∀i j p,F.raw.weight i j p=Real.exp (a*(u i j p:ℝ)))
    (hFlat:∀i j p,F.flat.weight i j p=Real.exp (a*(v i j p:ℝ)))
    (hSame:∀i j p,F.raw.weight i j p=F.flat.weight i j (F.shape i j p))
    (hDom:ActualNativePhysicalWeightDominatesLift432 F.flat a)
    (b:ℝ≥0∞)
    (hb:ActualNativePathBudget432
      (actualNativePathEnvelopePriceBank432 (actualNativeStrengthenedWeight432 F.flat (fun i j p=>(v i j p:ℝ)) (a+2*ν+δ))
        (fun i j p c d=>‖F.flat.coeff i j p c d‖)) b):
    let E:=actualOldNativeGroupedCompensatorEnvelope432 F L hL hn U rm a K hK
    let R:=actualNativeStrengthenedWeight432 Res (fun i j p=>(u i j p:ℝ)+(canonicalRoute (F.raw.lift i j p)).length) ν
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 R E.e1)
      (ENNReal.ofReal (K*(1+2/δ)^2)*(9*b)):=by
  intro E R
  let B:=actualNativeStrengthenedWeight432 F.flat (fun i j p=>(v i j p:ℝ)) (a+2*ν+δ)
  let g:=fun i j (p:F.flat.Path i j) c d=>‖F.flat.coeff i j p c d‖
  have hg:=actualNativeGaugeMassBudget432 B g (fun _ _ _ _ _=>norm_nonneg _) b hb
  apply actualNativeShapeWeightedPriceCompare432 R B F.shape E.e1 (actualNativeGaugeMassEnvelope432 B g)
    E.pos1 (fun i j p c d=>Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _))) _ (by positivity) _ hg
  intro i j p c d
  change F.raw.Path i j at p
  let q:=F.shape i j p
  let l:ℝ:=(canonicalRoute (F.raw.lift i j p)).length
  by_cases hz:F.flat.coeff i j q=0
  · have he:E.e1 i j p c d=0:=by
      change K*(1+l)^2*(∑d':Fin 3,‖F.flat.coeff i j q c d'‖)=0
      simp [hz]
    rw [he,mul_zero]
    exact mul_nonneg (mul_nonneg hK (sq_nonneg _)) (mul_nonneg (B.weight_nonneg _ _ _) (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _))))
  · have hlen:(u i j p:ℝ)=(v i j q:ℝ):=by
      have e:=hSame i j p
      rw [hRaw,hFlat] at e
      exact (mul_left_cancel₀ ha.ne' (Real.exp_injective e))
    have hd:=hDom i j q hz
    rw [hFlat,←F.sameLift i j p] at hd
    unfold actualOldNativeBandLiftLength432 at hd
    rw [←canonicalRoute_length,←hlen] at hd
    have hl:l≤(u i j p:ℝ):=le_of_mul_le_mul_left (Real.exp_le_exp.mp hd) ha
    let m:=∑d':Fin 3,‖F.flat.coeff i j q c d'‖
    have hm:0≤m:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
    change F.raw.weight i j p*Real.exp (a*l)*Real.exp (ν*((u i j p:ℝ)+l))*(K*(1+l)^2*m)≤_
    have hp:=actualNativeResidualCompPointReserve432 a ν δ l (u i j p) (F.raw.weight i j p) K m ha.le hν hδ (by positivity) hl (F.raw.weight_nonneg i j p) hK hm
    refine hp.trans ?_
    have hm':m≤∑c':Fin 3,∑d':Fin 3,‖F.flat.coeff i j q c' d'‖:=Finset.single_le_sum (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (Finset.mem_univ c)
    change (K*(1+2/δ)^2)*(F.raw.weight i j p*Real.exp ((a+2*ν+δ)*(u i j p:ℝ))*m)≤
      (K*(1+2/δ)^2)*(F.flat.weight i j q*Real.exp ((a+2*ν+δ)*(v i j q:ℝ))*(∑c':Fin 3,∑d':Fin 3,‖F.flat.coeff i j q c' d'‖))
    rw [hSame i j p,hlen]
    gcongr
    exact mul_nonneg (F.flat.weight_nonneg _ _ _) (Real.exp_nonneg _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeResidualCompPointReserve432
#print axioms Step17Source.Occupied.Marked.actualNativeResidualCompensatorExponentialPrice432
