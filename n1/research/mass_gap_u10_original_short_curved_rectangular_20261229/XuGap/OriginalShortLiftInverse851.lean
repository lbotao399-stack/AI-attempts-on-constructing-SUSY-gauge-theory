import XuGap.OriginalShortRectGramBound851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped Matrix
open Matrix
variable {X I:Type} [PseudoMetricSpace X] [Fintype I] [DecidableEq I]
 (x:I→X)(ρ:ℝ)(hρ:0≤ρ)
 (G G0 U V:Matrix I I ℂ)(hUG:U*G=1)
 (b b0 δ ε:ℝ)(hb:0≤b)(hb0:0≤b0)(hδ:0≤δ)(hε:0≤ε)
 (hU:originalShortWeightedRows851 x x ρ U b)(hV:originalShortWeightedRows851 x x ρ V b0)
 (hDiff:originalShortWeightedRows851 x x ρ (G0-G) δ)
 (hErr:originalShortWeightedRows851 x x ρ (1-G0*V) ε)
include hUG in
/-- Covariantly lifted flat inverse V need not be an exact inverse of
lifted Gram G0. Retain its original product defect explicitly. -/
theorem originalShortLiftInvDifference851:
    U-V=U*(1-G0*V)+(U*(G0-G))*V:=by
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc U (G0-G) V]
  rw [Matrix.sub_mul,Matrix.mul_sub,←Matrix.mul_assoc U G V,hUG,Matrix.one_mul]
  abel
include hUG hρ hb hb0 hδ hε hU hV hDiff hErr in
/-- Exact weighted inverse comparison including original curved
covariant-lift nonmultiplicativity. Neither lift is declared an
exact inverse, and no row/column volume factor is introduced. -/
theorem originalShortLiftInvBound851:
    originalShortWeightedRows851 x x ρ (U-V) (b*ε+b*δ*b0):=by
  rw [originalShortLiftInvDifference851 G G0 U V hUG]
  have h1:=originalShortWeightedMul851 x x x ρ hρ U (1-G0*V) b ε hU hErr hb hε
  have h2:=originalShortWeightedMul851 x x x ρ hρ U (G0-G) b δ hU hDiff hb hδ
  exact originalShortWeightedAdd851 x x ρ _ _ _ _ h1
    (originalShortWeightedMul851 x x x ρ hρ _ V (b*δ) b0 h2 hV (by positivity) hb0)
#print axioms originalShortLiftInvDifference851
#print axioms originalShortLiftInvBound851
end
end XuGap.NativeSchwartz
