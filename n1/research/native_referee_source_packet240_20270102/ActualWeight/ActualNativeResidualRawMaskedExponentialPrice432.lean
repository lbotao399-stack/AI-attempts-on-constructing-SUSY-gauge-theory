import ActualNativeShapeWeightedPriceCompare432
import ActualNativeStructuralZeroMask432
import ActualOldNativePhysicalGroupedResidualField432
import ActualNativePhysicalLocalRawWeightDom432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
variable (F:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config n)(rm:Link n→List Read)(a ν δ:ℝ)
local notation "Res" => actualOldNativeCompressionGroupedResidual432 F L hL hn U rm a
local notation "Comp" => ActualOldNativeSpinCompression432 n m

/-- Bad geometry only removes a zero envelope coefficient, never an
occurrence. The original raw complete price at extra a+2ν+δ pays the
residual decoration and its strengthened length whenever active. -/
theorem actualNativeResidualMaskedComponentPrice432(ha:0≤a)(hν:0≤ν)(hδ:0≤δ)
    (u:∀i j,F.raw.Path i j→ℕ)
    (f:∀i j,F.raw.Path i j→ActualNativeRealColorEnvelope432)
    (hf:∀i j p c d,0≤f i j p c d)(b:ℝ≥0∞)
    (hb:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualNativeStrengthenedWeight432 F.raw (fun i j p=>(u i j p:ℝ)) (a+2*ν+δ)) f) b):
    let R:=actualNativeStrengthenedWeight432 Res (fun i j p=>(u i j p:ℝ)+(canonicalRoute (F.raw.lift i j p)).length) ν
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 R
      (fun i j p=>if (canonicalRoute (F.raw.lift i j p)).length≤u i j p then f i j p else 0)) b:=by
  intro R
  let B:=actualNativeStrengthenedWeight432 F.raw (fun i j p=>(u i j p:ℝ)) (a+2*ν+δ)
  let g:=fun i j (p:F.raw.Path i j)=>if (canonicalRoute (F.raw.lift i j p)).length≤u i j p then f i j p else 0
  have hg:∀i j p c d,0≤g i j p c d:=by intro i j p c d;by_cases h:(canonicalRoute (F.raw.lift i j p)).length≤u i j p <;> simp [g,h,hf]
  have he:=actualNativeShapeWeightedPriceCompare432 R B (fun i j=>Equiv.refl _) g f hg hf 1 (by norm_num) b hb (by
    intro i j p c d
    change F.raw.Path i j at p
    by_cases h:(canonicalRoute (F.raw.lift i j p)).length≤u i j p
    · let l:ℝ:=(canonicalRoute (F.raw.lift i j p)).length
      have hl:l≤(u i j p:ℝ):=by dsimp [l]; exact_mod_cast h
      have hu:0≤(u i j p:ℝ):=by positivity
      have hw:Real.exp (a*l+ν*((u i j p:ℝ)+l))≤Real.exp ((a+2*ν+δ)*(u i j p:ℝ)):=by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hl),mul_nonneg hν (sub_nonneg.mpr hl),mul_nonneg hδ hu]
      change R.weight i j p*g i j p c d≤1*(B.weight i j p*f i j p c d)
      simp only [g,if_pos h,one_mul]
      change F.raw.weight i j p*Real.exp (a*l)*Real.exp (ν*((u i j p:ℝ)+l))*f i j p c d≤
        F.raw.weight i j p*Real.exp ((a+2*ν+δ)*(u i j p:ℝ))*f i j p c d
      rw [mul_assoc (F.raw.weight i j p),←Real.exp_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (F.raw.weight_nonneg i j p)) (hf i j p c d)
    · change R.weight i j p*g i j p c d≤1*(B.weight i j p*f i j p c d)
      simp only [g,if_neg h,Matrix.zero_apply,mul_zero,one_mul]
      exact mul_nonneg (B.weight_nonneg _ _ _) (hf i j p c d))
  change ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 R g) b
  rw [ENNReal.ofReal_one,one_mul] at he
  exact he
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeResidualMaskedComponentPrice432
