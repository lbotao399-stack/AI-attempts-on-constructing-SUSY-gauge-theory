import TargetEnclosingTest.Partials

/-! Build the unit plateau by the finite product of the original small bumps. There is no lower bound on distances within the moving group. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
def bump : ContDiffBump (0:E4) := ⟨1/8,1/4,by norm_num,by norm_num⟩

def profile (A : Finset J) (x : J → E4) (y : E4) : ℂ :=
  1 - ∏ i ∈ A, (1 - (bump (y - x i) : ℂ))

theorem profile_smooth (A : Finset J) :
    ContDiff ℝ ∞ (fun z : (J → E4) × E4 => profile A z.1 z.2) := by
  classical
  unfold profile
  apply contDiff_const.sub
  induction A using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    apply ContDiff.mul _ ih
    exact contDiff_const.sub <| Complex.ofRealCLM.contDiff.comp
      (bump.contDiff.comp (contDiff_snd.sub ((contDiff_apply ℝ E4 i).comp contDiff_fst)))

def shape (A : Finset J) (x : J → E4) (r : ℝ) (y : E4) : ℂ :=
  profile A (r⁻¹ • x) (r⁻¹ • y)

theorem scale_in_y (x : J → E4) (r : ℝ) (g : (J → E4) → E4 → ℂ)
    (m : ContDiff ℝ ∞ (fun z : (J → E4) × E4 => g z.1 z.2)) :
    ContDiff ℝ ∞ (fun y => g (r⁻¹ • x) (r⁻¹ • y)) := by
  have l : ContDiff ℝ ∞ (fun _ : E4 => r⁻¹ • x) := contDiff_const
  have j : ContDiff ℝ ∞ (fun y : E4 => r⁻¹ • y) := contDiff_id.const_smul _
  exact m.comp (l.prodMk j)

theorem shape_smooth (A : Finset J) (x : J → E4) (r : ℝ) :
    ContDiff ℝ ∞ (shape A x r) :=
  scale_in_y x r (profile A) (profile_smooth A)

theorem radial (x y : E4) {r : ℝ} (p : 0 < r) :
    dist (r⁻¹ • y - r⁻¹ • x) (0:E4) = dist y x / r := by
  rw [dist_zero_right,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,
    dist_eq_norm,div_eq_inv_mul]

omit [Fintype J] in
theorem inner {A : Finset J} {x : J → E4} {r : ℝ} (p : 0 < r)
    {i : J} (hi : i ∈ A) {y : E4} (s : dist y (x i) ≤ r/8) :
    shape A x r y = 1 := by
  have a : bump (r⁻¹ • y - (r⁻¹ • x) i) = 1 := by
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Pi.smul_apply,radial _ _ p]
    change _ ≤ 1/8
    rw [div_le_iff₀ p]
    linarith
  unfold shape profile
  rw [Finset.prod_eq_zero hi (by rw [a,Complex.ofReal_one,sub_self]),sub_zero]

omit [Fintype J] in
theorem outer {A : Finset J} {x : J → E4} {r : ℝ} (p : 0 < r)
    {y : E4} (s : ∀ i ∈ A, r/4 ≤ dist y (x i)) : shape A x r y = 0 := by
  unfold shape profile
  rw [Finset.prod_eq_one, sub_self]
  intro i q
  have a : bump (r⁻¹ • y - (r⁻¹ • x) i) = 0 := by
    apply bump.zero_of_le_dist
    rw [Pi.smul_apply,radial _ _ p]
    change 1/4 ≤ _
    rw [le_div_iff₀ p]
    linarith [s i q]
  rw [a,Complex.ofReal_zero,sub_zero]

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.bump
#print axioms TargetEnclosingTest.profile
#print axioms TargetEnclosingTest.profile_smooth
#print axioms TargetEnclosingTest.shape
#print axioms TargetEnclosingTest.scale_in_y
#print axioms TargetEnclosingTest.shape_smooth
#print axioms TargetEnclosingTest.radial
#print axioms TargetEnclosingTest.inner
#print axioms TargetEnclosingTest.outer
