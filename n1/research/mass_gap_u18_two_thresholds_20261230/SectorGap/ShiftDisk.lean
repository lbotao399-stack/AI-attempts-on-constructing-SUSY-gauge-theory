import SectorGap.DiskControl

/-!
# An anchor can be used on a translated disk

Only the source needs an anchor. The disks may have different centers,
and the translation need not have a limit. The estimate is pointwise
on the overlap, including all common zeros.
-/

noncomputable section
open Metric Set
namespace SectorGap.Multiplier

variable {R A V : ℝ} {f g u v : ℂ → ℂ} {b : ℂ}

theorem shifted_price (pos : 0 < R) (off : ‖b‖ ≤ R/8)
    (df : DifferentiableOn ℂ f (ball 0 R)) (dg : DifferentiableOn ℂ g (ball 0 R))
    (du : DifferentiableOn ℂ u (ball 0 R)) (dv : DifferentiableOn ℂ v (ball 0 R))
    (eq : ∀ z, Complex.exp (u z) * f z = Complex.exp (v (z+b)) * g (z+b))
    (bf : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ 1)
    (bg : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ 1)
    (w : ∃ y : ℝ, |y| ≤ R/8 ∧ Real.exp (-(A*V)) ≤ ‖f y‖)
    {z : ℂ} (hz : ‖z‖ ≤ R/8) :
    (u z).re ≤ (v (z+b)).re + 3*A*V := by
  let D := ball (0:ℂ) (7*R/8)
  let T (x : ℂ) := x+b
  have sub : D ⊆ ball 0 R := ball_subset_ball (by linarith)
  have maps : MapsTo T D (ball 0 R) := by
    intro x hx
    have m : ‖x‖ < 7*R/8 := mem_ball_zero_iff.mp hx
    exact mem_ball_zero_iff.mpr ((norm_add_le x b).trans_lt (by linarith))
  have dt : DifferentiableOn ℂ T D :=
    (differentiable_id.add (differentiable_const _)).differentiableOn
  let h (x : ℂ) := Complex.exp (u x - v (T x))
  have dh : DifferentiableOn ℂ h D := ((du.mono sub).sub (dv.comp dt maps)).cexp
  have e (x : ℂ) : g (T x) = h x * f x := by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (v (T x)))
    unfold h
    rw [← mul_assoc,← Complex.exp_add,show v (T x) + (u x - v (T x)) = u x by ring]
    exact (eq x).symm
  have q := shared pos df (dg.comp dt maps) dh (fun x _ => e x)
    (M := 0) (fun y hy => by rw [zero_mul,Real.exp_zero]; exact bf y hy)
    (fun y hy => by rw [zero_mul,Real.exp_zero]; exact bg _ (maps hy)) w hz
  rw [zero_add] at q
  rw [Complex.norm_exp,Real.exp_le_exp,Complex.sub_re] at q
  exact sub_le_iff_le_add'.mp q

theorem shifted (pos : 0 < R) (off : ‖b‖ ≤ R/8)
    (df : DifferentiableOn ℂ f (ball 0 R)) (dg : DifferentiableOn ℂ g (ball 0 R))
    (du : DifferentiableOn ℂ u (ball 0 R)) (dv : DifferentiableOn ℂ v (ball 0 R))
    (eq : ∀ z, Complex.exp (u z) * f z = Complex.exp (v (z+b)) * g (z+b))
    (bf : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ 1)
    (bg : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ 1)
    (w : ∃ y : ℝ, |y| ≤ R/8 ∧ Real.exp (-(A*V)) ≤ ‖f y‖)
    {z : ℂ} (hz : ‖z‖ ≤ R/8) :
    ‖g (z+b)‖ ≤ Real.exp (3*A*V) * ‖f z‖ := by
  have d := shifted_price pos off df dg du dv eq bf bg w hz
  have t := congrArg norm (eq z)
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp] at t
  apply le_of_mul_le_mul_left _ (Real.exp_pos (v (z+b)).re)
  rw [← t,← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr d) (norm_nonneg _)

end SectorGap.Multiplier
#print axioms SectorGap.Multiplier.shifted_price
#print axioms SectorGap.Multiplier.shifted
