import XuGap.ActualGroundFarPair
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]

/-- Exact real-normalized finite average of a family of literal
matrix identities. The n-dependent physical grid is instantiated only
after this algebra, avoiding dependent sum elaboration explosion. -/
theorem actualGroundFarMeanPairAbstract (r:ℝ) (z:ℂ) (A B:I→H) (u v:H)
    (h:∀ i,⟪u,A i⟫_ℂ=z*⟪B i,v⟫_ℂ):
    ⟪u,(r:ℂ)•∑ i,A i⟫_ℂ=z*⟪(r:ℂ)•∑ i,B i,v⟫_ℂ:=by
  rw [inner_smul_right,inner_smul_left,Complex.conj_ofReal,inner_sum,sum_inner]
  simp_rw [h,←Finset.mul_sum]
  ring

#print axioms XuGap.actualGroundFarMeanPairAbstract
end XuGap
