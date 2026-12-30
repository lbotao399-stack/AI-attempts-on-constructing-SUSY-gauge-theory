import Regularity.Carleman

/-!
# Absorbing a bounded perturbation with a fixed exterior error
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset


def imageD (a : Vec) (v : Trial) := radialOp a (flatOp v)

theorem image_eq (a : Vec) (v : Trial) (x : Vec) :
    (imageD a v).val x = radial a x (flatD v.val x) := by
  change atPoint x (radialOp a (flatOp v)) = _
  rw [radial_eval,flat_eval]

theorem form_lower (v : Trial) {f : Vec → ℝ} (p : ContDiff ℝ ∞ f)
    {δ : ℝ} (h : ∀ x, v.val x ≠ 0 → δ ≤ f x) :
    δ * form v v ≤ form v (timesOp _ p v) := by
  rw [form_self,←integral_const_mul,form_eq]
  apply integral_mono ((integrable_self v).const_mul _) (integrable_inner _ _)
  intro x
  change δ * ‖v.val x‖^2 ≤ ⟪v.val x,f x • v.val x⟫_ℝ
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  by_cases e : v.val x = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_right (h x e) (sq_nonneg _)

theorem scale_norm {b C : ℝ} (m : 0 ≤ b) (c : 0 ≤ C) {x y : Fiber}
    (p : ‖y‖^2 ≤ C*‖x‖^2 ∨ b ≤ 1) :
    ‖b • y‖^2 ≤ C * ‖b • x‖^2 + ‖y‖^2 := by
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg m,mul_pow,mul_pow]
  rcases p with p | p
  · nlinarith only [mul_le_mul_of_nonneg_left p (sq_nonneg b),sq_nonneg ‖y‖]
  have z : b^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ m p 2
  exact (mul_le_of_le_one_left (sq_nonneg _) z).trans
    (le_add_of_nonneg_left (mul_nonneg c (mul_nonneg (sq_nonneg _) (sq_nonneg _))))

theorem form_upper (v y : Trial) {f : Vec → ℝ} (p : ContDiff ℝ ∞ f)
    (m : ∀ x, 0 ≤ f x) {C : ℝ} (c : 0 ≤ C)
    (h : ∀ x, ‖y.val x‖^2 ≤ C * ‖v.val x‖^2 ∨ f x ≤ 1) :
    form (timesOp _ p y) (timesOp _ p y) ≤
      C * form (timesOp _ p v) (timesOp _ p v) + form y y := by
  simp only [form_self]
  have t := (integrable_self (timesOp _ p v)).const_mul C
  rw [←integral_const_mul,←integral_add t (integrable_self y)]
  exact integral_mono (integrable_self _) (t.add (integrable_self y))
    (fun x => scale_norm (m x) c (h x))

theorem absorbed (a : Vec) {c : ℝ} (hc : 0 < c) (d : ℝ) {t C δ : ℝ}
    (ht : 0 ≤ t) (v : Trial) (hC : 0 ≤ C)
    (b : ∀ x, ‖(imageD a v).val x‖^2 ≤ C * ‖v.val x‖^2 ∨ weight a c d t x ≤ 1)
    (h : ∀ x, v.val x ≠ 0 → δ ≤ gainFn a c x) :
    let w := timesOp _ (weight_smooth a hc d t) v
    (t*δ-C) * form w w ≤ form (imageD a v) (imageD a v) := by
  intro w
  have l := form_lower w (gain_smooth a hc) (δ:=δ) (fun x e => h x (fun z => e
    (show weight a c d t x • v.val x = 0 by rw [z,smul_zero])))
  have u := form_upper v (imageD a v) (weight_smooth a hc d t)
    (fun x => (Real.exp_pos _).le) hC b
  have f := carleman_form a hc d t v
  have q := (mul_le_mul_of_nonneg_left l ht).trans (f.trans u)
  rw [sub_mul,mul_assoc]
  exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact q)

#print axioms XuGap.MagneticGrid.Regularity.imageD
#print axioms XuGap.MagneticGrid.Regularity.image_eq
#print axioms XuGap.MagneticGrid.Regularity.form_lower
#print axioms XuGap.MagneticGrid.Regularity.scale_norm
#print axioms XuGap.MagneticGrid.Regularity.form_upper
#print axioms XuGap.MagneticGrid.Regularity.absorbed

end XuGap.MagneticGrid.Regularity
