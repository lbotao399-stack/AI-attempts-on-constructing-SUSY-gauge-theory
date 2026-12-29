import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-! Convert the whole one-entry column to a real bilinear expression.
No inverse, diagonalizability or rank assumption on the retained rows. -/

namespace ExteriorRead
open Matrix

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

noncomputable def energy (X : Matrix α ι ℂ) : ℝ :=
  ∑ i, ∑ j, ‖X i j‖ ^ 2

theorem energy_nonneg (X : Matrix α ι ℂ) : 0 ≤ energy X := by
  unfold energy
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

noncomputable def dotRe (X Y : Matrix α ι ℂ) : ℝ := (X * Yᴴ).trace.re

theorem dot_self (V : Matrix α ι ℂ) : dotRe V V = energy V := by
  simp only [dotRe, energy, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem dot_sq (V W : Matrix α ι ℂ) :
    dotRe V W ^ 2 ≤ energy V * energy W := by
  have h : |dotRe V W| ≤ ∑ p : α × ι, ‖V p.1 p.2‖ * ‖W p.1 p.2‖ := by
    unfold dotRe
    apply (Complex.abs_re_le_norm _).trans
    rw [Fintype.sum_prod_type, Matrix.trace]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Matrix.conjTranspose_apply, Complex.star_def, Complex.norm_conj]
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  apply hh.trans
  have f := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : α × ι => ‖V p.1 p.2‖) (fun p => ‖W p.1 p.2‖)
  simpa only [energy, Fintype.sum_prod_type] using f

omit [Fintype α] in
theorem carry_real (V : Matrix α ι ℂ) (K : Matrix ι ι ℂ) (C : Matrix ι β ℂ)
    {m : ℝ} (hk : K + Kᴴ = (2 * (m : ℂ)) • (C * Cᴴ)) :
    V * K * Vᴴ + (V * K * Vᴴ)ᴴ = (2 * (m : ℂ)) • ((V*C) * (V*C)ᴴ) := by
  have h := congrArg (fun T => V * T * Vᴴ) hk
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] using h

omit [Fintype α] in
/-- Each microscopic end includes its unitary charge conversion. -/
theorem retained_real (B : Matrix α ι ℂ) (K : Matrix ι ι ℂ) (J : Matrix ι ι ℂ)
    [DecidableEq ι] {m : ℝ} (hk : K + Kᴴ = (2 * (m : ℂ)) • (K * Kᴴ)) (hj : J * Jᴴ = 1) :
    B*K*Bᴴ + (B*K*Bᴴ)ᴴ = (2 * (m : ℂ)) • ((B*K*J) * (B*K*J)ᴴ) := by
  rw [Matrix.conjTranspose_mul (B*K) J, ← Matrix.mul_assoc (B * K * J) Jᴴ, Matrix.mul_assoc (B * K) J,
    hj, Matrix.mul_one]
  exact carry_real B K K hk

theorem trace_price (V : Matrix α ι ℂ) (H : Matrix ι ι ℂ) (C : Matrix ι β ℂ)
    {m : ℝ} (hh : H + Hᴴ = (2 * (m : ℂ)) • (C * Cᴴ)) :
    m * energy (V*C) = dotRe (V*H) V := by
  rw [← dot_self, dotRe, dotRe]
  have h := congrArg (fun Z => (Matrix.trace Z).re) (carry_real V H C hh)
  simp only [trace_add, trace_conjTranspose, Complex.star_def, Complex.add_re,
    Complex.conj_re, trace_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at h
  linarith

end ExteriorRead

#print axioms ExteriorRead.energy
#print axioms ExteriorRead.energy_nonneg
#print axioms ExteriorRead.dotRe
#print axioms ExteriorRead.dot_self
#print axioms ExteriorRead.dot_sq
#print axioms ExteriorRead.carry_real
#print axioms ExteriorRead.retained_real
#print axioms ExteriorRead.trace_price
