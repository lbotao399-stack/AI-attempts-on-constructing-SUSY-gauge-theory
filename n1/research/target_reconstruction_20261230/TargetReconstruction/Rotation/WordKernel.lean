import TargetReconstruction.Rotation.WordRoot

/-! # The cone bound for the continued cosine transform -/

namespace TargetReconstruction.Rotation.Word
open Complex MeasureTheory Filter Topology Metric Paper
noncomputable section

def width (R r : ℝ) := (r/(32*R))^2

lemma width_ge {R r : ℝ} (hR : 0 < R) (hr : 32*R ≤ r) : 1 ≤ width R r := by
  have h : 1 ≤ r/(32*R) := (one_le_div (by positivity)).mpr hr
  unfold width
  nlinarith

set_option maxHeartbeats 400000 in
private lemma geom {R r : ℝ} (hR : 0 < R) (hr : 32*R ≤ r)
    {z : ℂ} (hz : ‖z‖ < 8 * width R r) (he : z.re < 3/4) :
    R + r * |z.sqrt.im| ≤ r * (1-z).sqrt.re := by
  have hd := width_ge hR hr
  have rp : 0 < r := by linarith
  have e : ‖z‖ ^ 2 - ‖1-z‖ ^ 2 = 2*z.re-1 := by
    simp [Complex.sq_norm, normSq_apply]
    ring
  have hsum : 1 ≤ ‖z‖ + ‖1-z‖ := by simpa using norm_add_le z (1-z)
  have gap : ‖z‖ - ‖1-z‖ ≤ 1/2 := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_right h (by linarith : 0 < ‖z‖ + ‖1-z‖)]
  let a := (1-z).sqrt.re
  let b := |z.sqrt.im|
  have ap : 0 ≤ a := by
    unfold a
    rw [Complex.sqrt, cpow_inv_two_re]
    positivity
  have bp : 0 ≤ b := abs_nonneg _
  have aux (w : ℂ) : w.sqrt.re ^ 2 + w.sqrt.im ^ 2 = ‖w‖ ∧
      w.sqrt.re ^ 2 - w.sqrt.im ^ 2 = w.re := by
    constructor
    · rw [← show ‖w.sqrt‖ ^ 2 = ‖w‖ by rw [← norm_pow, root_sq], Complex.sq_norm, normSq_apply]
      ring
    · simpa [pow_two, mul_re] using congrArg Complex.re (root_sq w)
  obtain ⟨e₁,e₂⟩ := aux (1-z)
  obtain ⟨e₃,e₄⟩ := aux z
  rw [sub_re, one_re] at e₂
  have hg : 1/4 ≤ a^2 - b^2 := by
    unfold a b
    rw [sq_abs]
    linarith
  have hbig : ‖1-z‖ ≤ 9 * width R r := by linarith [norm_sub_le (1:ℂ) z, norm_one (α := ℂ)]
  have ab : a + b ≤ 8 * (r/(32*R)) := by
    have ha : a^2 ≤ 9 * width R r := by unfold a; nlinarith [sq_nonneg (1-z).sqrt.im]
    have hb : b^2 ≤ 8 * width R r := by unfold b; rw [sq_abs]; nlinarith [sq_nonneg z.sqrt.re]
    unfold width at ha hb
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [ha, hb, sq_nonneg (a-b)]
  have ab' : R * (a+b) ≤ r/4 := by
    apply (mul_le_mul_of_nonneg_left ab hR.le).trans_eq
    field_simp
    <;> ring
  have hab : 0 < a+b := by nlinarith only [ap,bp,hg]
  apply le_of_mul_le_mul_right _ hab
  change (R + r*b)*(a+b) ≤ r*a*(a+b)
  linarith only [ab', mul_le_mul_of_nonneg_left hg rp.le]

def kernel (R r : ℝ) (i j : Fin 4) (z : ℂ) (q : Space) :=
  exp (-((r:ℂ) * (1-z).sqrt - R) * q i) * cos (z.sqrt * (↑(r * q j : ℝ)))

lemma kernel_diff (R r : ℝ) (i j : Fin 4) (q : Space) {z : ℂ} (hz : z.re < 3/4) :
    DifferentiableAt ℂ (fun w => kernel R r i j w q) z := by
  have h : 1-z ∈ slitPlane := Or.inl (by rw [sub_re, one_re]; linarith)
  have hs := (differentiableAt_sqrt h).comp z (differentiableAt_const _ |>.sub differentiableAt_id)
  exact (((((hs.const_mul r).sub_const R).neg).mul_const (q i)).cexp).mul (cos_root_diff _ _)

lemma kernel_bound {R r : ℝ} (hR : 0 < R) (hr : 32*R ≤ r)
    {z : ℂ} (hz : ‖z‖ < 8 * width R r) (he : z.re < 3/4)
    {i j : Fin 4} {q : Space} (hq : q ∈ ConeAt i) (hj : j ≠ i) :
    ‖kernel R r i j z q‖ ≤ 1 := by
  have hji : |q j| ≤ q i := by
    have h : q j ^ 2 ≤ q i ^ 2 := le_trans (Finset.single_le_sum
      (f := fun k => q k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr
        ⟨hj, Finset.mem_univ j⟩)) hq.2
    nlinarith [hq.1, sq_abs (q j)]
  have rp : 0 ≤ r := by linarith
  rw [kernel, norm_mul, norm_exp]
  apply (mul_le_mul_of_nonneg_left (cos_bound _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_one_iff]
  simp only [mul_re, neg_re, sub_re, mul_im, ofReal_re, ofReal_im, zero_mul,
    mul_zero, sub_zero, zero_add, abs_mul, abs_of_nonneg rp]
  linarith [mul_le_mul_of_nonneg_right (geom hR hr hz he) hq.1,
    mul_le_mul_of_nonneg_left hji (mul_nonneg rp (abs_nonneg z.sqrt.im))]
