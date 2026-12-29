import VacuumRank.FiniteLaw

/-! A complete line of either sign contributes 2 modulo 4. One
derivative on an odd complete reading has no vacuum counterterm. -/

namespace VacuumRank

/-- Here p and n count positive and negative complete lines. -/
theorem odd_impossible (p n : ℕ) (index : ℤ) (hi : 4 ∣ index)
    (ho : (p+n)%2 = 1) : 2*(p:ℤ) - 2*(n:ℤ) ≠ index := by omega

theorem append_odd (p n : ℕ) (he : (p+n)%2 = 0) :
    (p+1+n)%2 = 1 ∧ (p+(n+1))%2 = 1 := by omega

/-- The scalar subtraction is unrestricted if the inserted coordinate
vanishes at the origin. -/
theorem compensation (p d v : ℂ) (h : v = 0) : d - p*v = d := by simp [h]

/-- The stages need only the real bound on compensated quantities,
even when the numerical exponential is not real. -/
theorem first_response {a ρ b I : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hi : 0 ≤ I)
    (Z Y Y₁ : ℂ)
    (hz : 1/2 ≤ Z.re)
    (he : Y = Z * (a * ρ * I : ℝ))
    (hd : Y₁.re ≤ b) (ht : ‖Y - (ρ:ℂ)*Y₁‖ ≤ ρ) :
    I ≤ 2*(b+1)/a := by
  have hy := (le_abs_self _).trans ((Complex.abs_re_le_norm (Y-(ρ:ℂ)*Y₁)).trans ht)
  rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, he,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hy
  have hl := mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ a*ρ*I)
  have hu := mul_le_mul_of_nonneg_left hd hρ.le
  apply (le_div_iff₀ ha).mpr
  apply le_of_mul_le_mul_left _ hρ
  nlinarith

theorem soft_pair {u f g : ℝ} (hu : 0 ≤ u) :
    2*u*f*g ≤ u*(f^2+g^2) := by
  nlinarith [mul_nonneg hu (sq_nonneg (f-g))]

open MeasureTheory

/-- First moments under a single finite law. F and G can be the
total squared norms of the original rows before the two projections. -/
theorem inner_integral {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {F G f g : Ω → ℝ} {u B : ℝ} (hu : 0 ≤ u)
    (hf : Integrable F ν) (hg : Integrable G ν)
    (h : Integrable (fun x => 2*u*f x*g x) ν)
    (hp : ∀ᵐ x ∂ν, f x ^ 2 ≤ F x ∧ g x ^ 2 ≤ G x)
    (hb : (∫ x, F x ∂ν) + (∫ x, G x ∂ν) ≤ B) :
    (∫ x, 2*u*f x*g x ∂ν) ≤ u*B := by
  have hh := mul_le_mul_of_nonneg_left hb hu
  rw [← integral_add hf hg, ← integral_const_mul] at hh
  refine le_trans (integral_mono_ae h ((hf.add hg).const_mul u) ?_) hh
  filter_upwards [hp] with x hx
  exact (soft_pair (f := f x) (g := g x) hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add hx.1 hx.2) hu)

end VacuumRank

#print axioms VacuumRank.odd_impossible
#print axioms VacuumRank.append_odd
#print axioms VacuumRank.compensation
#print axioms VacuumRank.first_response
#print axioms VacuumRank.soft_pair
#print axioms VacuumRank.inner_integral
