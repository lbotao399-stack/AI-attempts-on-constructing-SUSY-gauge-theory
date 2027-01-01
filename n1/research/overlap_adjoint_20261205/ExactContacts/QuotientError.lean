import ExactContacts.PhysicalGrid

/-!
# Quotient stability for a signed denominator and a complex numerator
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}

theorem quotient_error {a b x : ℝ} {y z : ℂ} (p : 0 < a) (k : 0 ≤ x)
    (u : 0 ≤ ε) (v : ε ≤ 1/2)
    (A : |b-a| ≤ ε*a) (B : ‖y-z‖ ≤ ε*x) (C : ‖z/(a:ℂ)‖ ≤ x/a) :
    a/2 ≤ b ∧ ‖y/(b:ℂ)-z/(a:ℂ)‖ ≤ 4*ε*(x/a) := by
  have w : a/2 ≤ b := by
    have h := (abs_le.mp A).1
    linarith [mul_le_mul_of_nonneg_right v p.le]
  have h := (half_pos p).trans_le w
  refine ⟨w,?_⟩
  have f : (b:ℂ)*(y/b-z/a) = y-z-((b:ℂ)-a)*(z/a) := by
    have e : (a:ℂ) ≠ 0 := by exact_mod_cast p.ne'
    have t : (b:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp
    ring
  apply le_of_mul_le_mul_left _ h
  conv_lhs => lhs; rw [← Complex.norm_of_nonneg h.le]
  rw [← norm_mul,f]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply (add_le_add B (mul_le_mul A C (norm_nonneg _) (by positivity))).trans
  exact le_trans (le_of_eq (by field_simp; ring))
    (mul_le_mul_of_nonneg_right w (show 0 ≤ 4*ε*(x/a) by positivity))

end ExactContacts.Sampling
