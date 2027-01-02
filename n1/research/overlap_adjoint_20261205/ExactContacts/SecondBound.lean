import ExactContacts.TiltCurvature

/-!
# The original variance bound persists after tilting
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {ε : ℝ}

theorem second_dominate (u : |t| ≤ h/2) (U : Config n) :
    h^2 * l.second β t U ≤
      8*(‖l.multiplier β ((-(h/2):ℝ):ℂ) U-1‖^2 + ‖l.multiplier β ((h/2:ℝ):ℂ) U-1‖^2) := by
  rw [l.multiplier_diff_real,l.multiplier_diff_real,neg_neg,neg_mul (h/2)]
  have a : |-t*l.deviation β U| ≤ |h/2*l.deviation β U| := by
    rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg ((abs_nonneg _).trans u)]
    exact mul_le_mul_of_nonneg_right u (abs_nonneg _)
  refine (le_of_eq ?_).trans (two_endpoints _ _ a)
  unfold second
  ring

theorem tilted_second (g : l.Stable β h ε) (u : |t| ≤ h/2) :
    h^2 * (∫ U, l.second β t U*l.W β U ∂linkMeasure n) ≤ 16*ε^2*l.Z β := by
  let f (x : ℝ) (U : Config n) := ‖l.multiplier β (x:ℂ) U-1‖^2*l.W β U
  have i (x : ℝ) : Integrable (f x) (linkMeasure n) :=
    l.test_int β (((l.multiplier_cont β (x:ℂ)).sub continuous_const).norm.pow 2)
  have a (x : ℝ) (v : |x| ≤ h/2) : (∫ U, f x U ∂linkMeasure n) ≤ ε^2*l.Z β :=
    (g.2 (x:ℂ) (by rw [Complex.norm_real,Real.norm_eq_abs]; exact v)).1
  have p := (abs_nonneg _).trans u
  have q := a (-(h/2)) (by rw [abs_neg,abs_of_nonneg p])
  have w := a (h/2) (by rw [abs_of_nonneg p])
  rw [←integral_const_mul]
  refine (integral_mono ((l.test_int β (l.second_continuous β t)).const_mul _)
    (((i (-(h/2))).add (i (h/2))).const_mul 8) ?_).trans ?_
  · intro U
    dsimp only [Pi.add_apply,f]
    convert mul_le_mul_of_nonneg_right (l.second_dominate u (β:=β) U) (l.nn β U) using 1 <;> ring
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (i _) (i _)]
  linarith only [q,w]

end TiltLaw

end ExactContacts.Curvature
