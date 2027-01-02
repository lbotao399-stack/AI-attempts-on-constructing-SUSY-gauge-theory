import ActualPortThermalLocalTier432
/-! Actual original Dough is Flour univ, i.e. only Wheat even
subsets. Therefore every actual scalar-free coefficient has
degree at least TWO, not just one. This sharpens the true local
coBooks budget by H^-2. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Pastry Matrix Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 500000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortPastryEvenResidualTier432(X:Dough n)(H:ℝ)(hH:1≤H):
    tier 1 (actualPortPastryResidual432 X).val≤(H^2)⁻¹*tier H X.val:=by
  apply actualPortPastryResidualTierGrade432 X H hH 2
  intro s hs hsmall
  apply (fineShape X).door
  intro hW
  have he:Even s.card:=(Finset.mem_filter.mp hW).2
  have hp:0<s.card:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  obtain ⟨r,hr⟩:=he
  omega
end
end Paper
#print axioms Paper.actualPortPastryEvenResidualTier432
