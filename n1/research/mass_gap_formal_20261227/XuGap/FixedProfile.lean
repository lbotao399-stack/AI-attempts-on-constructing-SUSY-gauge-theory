import XuGap.ProfileWall
import XuGap.ProfileChange
import XuGap.WallConservation

/-!
# All admissible time and spatial profiles give the same commutator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
variable {h : ℝ → ℝ} {r R : ℝ}
variable {M : Type*} [AddCommGroup M] [Module ℝ M]
    {K : Set Momentum} (B : RaisedStress M K)

def fixedProfile (R : ℝ) := hookChi R * hookD 0 (hookTheta 1)

theorem fixedProfile_compact (hR : 1 ≤ R) : HasCompactSupport (fixedProfile R).val :=
  hookChi_compact (zero_lt_one.trans_le hR) (show InStrip R (hookD 0 (hookTheta 1))
    from fun x hx => theta_strip zero_lt_one x (hR.trans_lt hx))

theorem RaisedStress.profile_fixed (hR : 1 ≤ R) (ha : apart (hookShell R) K)
    (hh : ContDiff ℝ ∞ h) (hs : ∀ s, R < |s| → h s = 0) (hm : (∫ s, h s) = 1)
    {φ : Spatial → ℝ} (ho : ∀ y, ‖y‖ ≤ 2*R → φ y = 1) (hz : ∀ y, 3*R ≤ ‖y‖ → φ y = 0)
    {f : HookFn} (hf : ∀ x, f.val x = φ (spatialPart x) * h (timePart x)) (j : HookIdx) :
    B.T j 0 f = B.T j 0 (fixedProfile R) := by
  have hr := zero_lt_one.trans_le hR
  obtain ⟨w,hw,he,hd⟩ := profile_change hR hh hs hm
  rw [B.wall_fixed hr ha hh hs ho hz hf,fixedProfile,← sub_eq_zero,← map_sub,← mul_sub,hd]
  exact B.time_zero hr ha j hw he

theorem RaisedStress.from_profile (hR : 1 ≤ R) (ha : apart (hookShell R) K)
    {P : HookIdx → M} (hp : ∀ j, B.T j 0 (fixedProfile R) = P j) : StressLaw B P R := by
  intro g φ hg _ hs hm ho hz f hf j
  exact (B.profile_fixed hR ha hg hs hm ho hz hf j).trans (hp j)

#print axioms XuGap.fixedProfile_compact
#print axioms XuGap.RaisedStress.profile_fixed
#print axioms XuGap.RaisedStress.from_profile

end XuGap
