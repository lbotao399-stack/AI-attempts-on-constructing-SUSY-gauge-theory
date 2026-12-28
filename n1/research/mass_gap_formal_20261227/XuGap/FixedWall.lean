import XuGap.FixedProfile

/-!
# The fixed-profile local commutator is exactly constant at large radii
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
variable {h : ℝ → ℝ} {r R : ℝ}
variable {M : Type*} [AddCommGroup M] [Module ℝ M]
    {K : Set Momentum} (B : RaisedStress M K)

theorem fixedProfile_support (hR : 1 ≤ R) {t : ℝ} (ht : R ≤ t) :
    tsupport (fixedProfile R - fixedProfile t).val ⊆
      {x | |timePart x| ≤ R ∧ 2*R ≤ ‖spatialPart x‖} := by
  have hp := zero_lt_one.trans_le hR
  apply closure_minimal _ ((isClosed_le timePart.continuous.abs continuous_const).inter
    (isClosed_le continuous_const spatialPart.continuous.norm))
  intro x hx
  change (hookChi R).val x * (hookD 0 (hookTheta 1)).val x -
    (hookChi t).val x * (hookD 0 (hookTheta 1)).val x ≠ 0 at hx
  constructor
  · exact le_of_not_gt fun he => hx (by
      rw [theta_strip zero_lt_one x (hR.trans_lt he),mul_zero,mul_zero,sub_self])
  · exact le_of_not_gt fun he => hx (by
      rw [hookChi_one hp x he.le,hookChi_one (hp.trans_le ht) x (by linarith),sub_self])

theorem RaisedStress.wall_constant (hR : 1 ≤ R) (h : r < R) (hk : K ⊆ localCone r)
    {t : ℝ} (ht : R ≤ t) (j : HookIdx) :
    B.T j 0 (fixedProfile R) = B.T j 0 (fixedProfile t) := by
  rw [← sub_eq_zero,← map_sub]
  refine B.locality _ _ _ ?_
    (fun x hx y hy => stress_strip h x (fixedProfile_support hR ht hx) y (hk hy))
  rw [sub_eq_add_neg]
  exact (fixedProfile_compact hR).add (fixedProfile_compact (hR.trans ht)).neg'

#print axioms XuGap.fixedProfile_support
#print axioms XuGap.RaisedStress.wall_constant

end XuGap
