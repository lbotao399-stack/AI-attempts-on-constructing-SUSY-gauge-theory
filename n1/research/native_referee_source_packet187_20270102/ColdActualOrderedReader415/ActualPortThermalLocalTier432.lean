import YM.CF.Pastry.Bliss
import YM.CF.Support.Hit
/-! Degree-price reduction of the true original Pastry tier. The
scalar-free coefficient part inherits H^-1 (or H^-q with a true
degree floor), and the exact same original per-anchor hitE source
keeps that factor. This is local, not a whole-volume norm claim. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Pastry Matrix Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n]
def actualPortPastryResidual432(X:Dough n):Dough n:=X-hollow (pane X)
theorem actualPortPastryResidualCrumb432(X:Dough n)(s:Finset n):
    crumb (actualPortPastryResidual432 X).val s=if s=∅ then 0 else crumb X.val s:=by
  unfold actualPortPastryResidual432 hollow
  change crumb (X.val-pane X • (1:FC n)) s=_
  change X.val s ∅-(pane X • (1:FC n)) s ∅=_
  by_cases hs:s=∅
  · subst s; simp [pane,mast,crumb]
  · simp [hs,Matrix.one_apply,crumb]
theorem actualPortPastryResidualTierGrade432(X:Dough n)(H:ℝ)(hH:1≤H)
    (q:ℕ)(hq:∀s:Finset n,s≠∅→s.card<q→crumb X.val s=0):
    tier 1 (actualPortPastryResidual432 X).val≤(H^q)⁻¹*tier H X.val:=by
  unfold tier
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  rw [actualPortPastryResidualCrumb432 X s]
  have hpos:0<H:=lt_of_lt_of_le zero_lt_one hH
  by_cases hs:s=∅
  · rw [if_pos hs,norm_zero,mul_zero]
    positivity
  rw [if_neg hs,one_pow,one_mul]
  by_cases hsmall:s.card<q
  · rw [hq s hs hsmall,norm_zero,mul_zero,mul_zero]
  · have hp:H^q≤H^s.card:=pow_le_pow_right₀ hH (Nat.le_of_not_gt hsmall)
    have hd:(H^q)⁻¹*H^s.card≥1:=by
      rw [←div_eq_inv_mul]
      exact (le_div_iff₀ (pow_pos hpos _)).mpr (by simpa using hp)
    rw [←mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) hd
theorem actualPortPastryResidualTier432(X:Dough n)(H:ℝ)(hH:1≤H):
    tier 1 (actualPortPastryResidual432 X).val≤H⁻¹*tier H X.val:=by
  simpa using actualPortPastryResidualTierGrade432 X H hH 1
    (fun s h hs=>by exfalso;exact h (Finset.card_eq_zero.mp (by omega)))
end
end Paper
#print axioms Paper.actualPortPastryResidualCrumb432
#print axioms Paper.actualPortPastryResidualTierGrade432
#print axioms Paper.actualPortPastryResidualTier432
