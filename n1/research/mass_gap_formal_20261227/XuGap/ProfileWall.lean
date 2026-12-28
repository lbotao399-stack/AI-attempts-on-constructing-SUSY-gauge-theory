import XuGap.TimeLift

/-!
# A change of the spatial wall has support in the spacelike shell
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
variable {h : ℝ → ℝ} {r R : ℝ}
variable {M : Type*} [AddCommGroup M] [Module ℝ M]
    {K : Set Momentum} (B : RaisedStress M K)

theorem profile_wall_support (hR : 0 < R) (hh : ContDiff ℝ ∞ h)
    (hs : ∀ s, R < |s| → h s = 0) {φ : Spatial → ℝ}
    (ho : ∀ y, ‖y‖ ≤ 2*R → φ y = 1) (hz : ∀ y, 3*R ≤ ‖y‖ → φ y = 0)
    {f : HookFn} (hf : ∀ x, f.val x = φ (spatialPart x) * h (timePart x)) :
    tsupport (f - hookChi R * timeLift h hh).val ⊆ hookShell R := by
  apply closure_minimal _ (hookShell_compact R).isClosed
  intro x hx
  change f.val x - (hookChi R).val x * h (timePart x) ≠ 0 at hx
  rw [hf] at hx
  refine ⟨⟨le_of_not_gt (fun he => hx (by rw [hs _ he,mul_zero,mul_zero,sub_zero])),?_⟩,?_⟩
  · exact le_of_not_gt fun he => hx (by rw [hz _ he.le,hookChi_zero hR _ he.le,sub_self])
  · exact le_of_not_gt fun he => hx (by rw [ho _ he.le,hookChi_one hR _ he.le,sub_self])

theorem RaisedStress.wall_fixed (hR : 0 < R) (ha : apart (hookShell R) K)
    (hh : ContDiff ℝ ∞ h) (hs : ∀ s, R < |s| → h s = 0) {φ : Spatial → ℝ}
    (ho : ∀ y, ‖y‖ ≤ 2*R → φ y = 1) (hz : ∀ y, 3*R ≤ ‖y‖ → φ y = 0)
    {f : HookFn} (hf : ∀ x, f.val x = φ (spatialPart x) * h (timePart x)) (j : HookIdx) :
    B.T j 0 f = B.T j 0 (hookChi R * timeLift h hh) := by
  have e := profile_wall_support hR hh hs ho hz hf
  rw [← sub_eq_zero,← map_sub]
  exact B.locality _ _ _ ((hookShell_compact R).of_isClosed_subset
    (isClosed_tsupport _) e) (fun x hx => ha x (e hx))

#print axioms XuGap.profile_wall_support
#print axioms XuGap.RaisedStress.wall_fixed

end XuGap
