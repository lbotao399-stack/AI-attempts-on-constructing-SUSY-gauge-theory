import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-dimensional analytic steps in the volume estimates

The first estimate uses the polar area variable r². The remaining estimates
apply on straight segments parametrised by [0,1] in any real normed space.
-/

open Set
namespace HarmonicPencil

private theorem increasing (f g : ℝ → ℝ) (R : ℝ)
    (hf : ∀ t ∈ Icc 0 R, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 R, 0 ≤ g t) : MonotoneOn f (Icc 0 R) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 R)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hg t (interior_subset ht))

/-- At a constrained minimum only the initial one-sided sign is needed.
The area between two sublevel radii per unit angle is (y² - x²) / 2. -/
theorem polar_width (f g j : ℝ → ℝ) (R κ a x y : ℝ)
    (hf : ∀ t ∈ Icc 0 R, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 R, HasDerivAt g (j t) t)
    (hj : ∀ t ∈ Icc 0 R, κ ≤ j t) (h0 : 0 ≤ g 0)
    (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R) (hxy : x ≤ y)
    (ha : |f x| ≤ a) (hb : |f y| ≤ a) :
    κ * (y^2 - x^2) ≤ 4 * a := by
  have hm : MonotoneOn (fun t => g t - κ*t) (Icc 0 R) := by
    apply increasing _ (fun t => j t - κ)
    · intro t ht
      simpa using (hg t ht).sub ((hasDerivAt_id' t).const_mul κ)
    · exact fun t ht => sub_nonneg.mpr (hj t ht)
  have hm' : MonotoneOn (fun t => f t - (κ/2)*(t*t)) (Icc 0 R) := by
    apply increasing _ (fun t => g t - κ*t)
    · intro t ht
      have d := hasDerivAt_id' t
      convert (hf t ht).sub ((d.mul d).const_mul (κ/2)) using 1
      ring
    · intro t ht
      exact le_trans (by simpa using h0 : 0 ≤ g 0 - κ * 0)
        (hm ⟨le_rfl, le_trans ht.1 ht.2⟩ ht ht.1)
  have h := hm' hx hy hxy
  dsimp at h
  linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]

section Segment
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem segment_bound (f g : ℝ → E) (C : ℝ)
    (hf : ∀ t ∈ Icc 0 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 1, ‖g t‖ ≤ C) (h0 : f 0 = 0) :
    ∀ t ∈ Icc 0 1, ‖f t‖ ≤ C := by
  have hc := (norm_nonneg (g 0)).trans (hg 0 ⟨le_rfl, zero_le_one⟩)
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hf x hx).hasDerivWithinAt) (fun x hx => hg x (Ico_subset_Icc_self hx)) t ht
  rw [h0, sub_zero, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right hc ht.2)

/-- A quadratic Taylor estimate with uniform control of the second derivative
along the segment. In the square chart the coefficient p is h². -/
theorem square_segment (f g j : ℝ → E) (p : E) (C : ℝ)
    (hf : ∀ t ∈ Icc 0 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 1, HasDerivAt g (j t) t)
    (hj : ∀ t ∈ Icc 0 1, ‖j t - (2 : ℝ) • p‖ ≤ C) :
    ‖f 1 - (f 0 + g 0 + p)‖ ≤ C := by
  have h₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t - (g 0 + (2*t) • p)‖ ≤ C := by
    apply segment_bound _ (fun t => j t - (2 : ℝ) • p) _ _ hj
    · simp
    · intro t ht
      simpa using (hg t ht).sub ((((hasDerivAt_id' t).const_mul 2).smul_const p).const_add (g 0))
  have h₂ : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - (f 0 + t • g 0 + (t*t) • p)‖ ≤ C := by
    apply segment_bound _ (fun t => g t - (g 0 + (2*t) • p)) _ _ h₁
    · simp
    · intro t ht
      have d := hasDerivAt_id' t
      simpa [two_mul] using (hf t ht).sub
        (((d.smul_const (g 0)).const_add (f 0)).add ((d.mul d).smul_const p))
  simpa using h₂ 1 ⟨zero_le_one, le_rfl⟩

/-- The cubic analogue. All constants here come from three segment bounds.
In the radial chart p = ‖h‖² • h. -/
theorem cubic_segment (f g j k : ℝ → E) (p : E) (C : ℝ)
    (hf : ∀ t ∈ Icc 0 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 1, HasDerivAt g (j t) t)
    (hj : ∀ t ∈ Icc 0 1, HasDerivAt j (k t) t)
    (hk : ∀ t ∈ Icc 0 1, ‖k t - (6 : ℝ) • p‖ ≤ C) :
    ‖f 1 - (f 0 + g 0 + (1 / 2 : ℝ) • j 0 + p)‖ ≤ C := by
  have h₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖j t - (j 0 + (6*t) • p)‖ ≤ C := by
    apply segment_bound _ (fun t => k t - (6 : ℝ) • p) _ _ hk
    · simp
    · intro t ht
      simpa using (hj t ht).sub ((((hasDerivAt_id' t).const_mul 6).smul_const p).const_add (j 0))
  have h₂ : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t - (g 0 + t • j 0 + (3*(t*t)) • p)‖ ≤ C := by
    apply segment_bound _ (fun t => j t - (j 0 + (6*t) • p)) _ _ h₁
    · simp
    · intro t ht
      have d := hasDerivAt_id' t
      have de : HasDerivAt (fun x : ℝ => 3*(x*x)) (6*t) t := by
        convert (d.mul d).const_mul 3 using 1
        ring
      simpa using (hg t ht).sub
        (((d.smul_const (j 0)).const_add (g 0)).add (de.smul_const p))
  have h₃ : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f t - (f 0 + t • g 0 + (t*t/2) • j 0 + (t*t*t) • p)‖ ≤ C := by
    apply segment_bound _ (fun t => g t - (g 0 + t • j 0 + (3*(t*t)) • p)) _ _ h₂
    · simp
    · intro t ht
      have d := hasDerivAt_id' t
      have d₂ : HasDerivAt (fun x : ℝ => x*x/2) t t := by
        convert (d.mul d).div_const 2 using 1
        ring
      have d₃ : HasDerivAt (fun x : ℝ => x*x*x) (3*(t*t)) t := by
        convert (d.mul d).mul d using 1
        ring
      simpa using (hf t ht).sub
        ((((d.smul_const (g 0)).const_add (f 0)).add (d₂.smul_const (j 0))).add (d₃.smul_const p))
  simpa using h₃ 1 ⟨zero_le_one, le_rfl⟩

/-- Coarse quadratic remainder suffices for the radius estimate. -/
theorem square_radius (d R : ℝ) (hR : 0 ≤ R)
    (h : (3 / 4) * d^2 ≤ 2*R^2 + R*d) : d ≤ 4*R := by
  by_contra! hd
  nlinarith [mul_pos (sub_pos.mpr hd) (show 0 < d by linarith),
    mul_nonneg hR (sub_nonneg.mpr hd.le)]

/-- Scale selection for the radial cubic. The elementary segment estimate
permits an error of d³/4, larger than the integral Taylor error in Lemma R. -/
theorem cubic_radius (d R : ℝ) (hR : 0 ≤ R)
    (h : (3 / 4) * d^3 ≤ 2*R^3 + R^2*d + (1/2)*R*d^2) : d ≤ 4*R := by
  by_contra! hd
  have hd' : 0 < d := by linarith
  have hp := sub_pos.mpr hd
  linarith only [h, mul_pos hp (pow_pos hd' 2), mul_nonneg hp.le (sq_nonneg R),
    mul_nonneg hp.le (mul_nonneg hR hd'.le), pow_pos hd' 3]

/-- The cubic radius bound directly from derivatives on the segment. Here d
is the length of the input displacement and R bounds the chosen scales. -/
theorem cubic_localisation (f g j k : ℝ → E) (p : E) (d R : ℝ)
    (hf : ∀ t ∈ Icc 0 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 1, HasDerivAt g (j t) t)
    (hj : ∀ t ∈ Icc 0 1, HasDerivAt j (k t) t)
    (hk : ∀ t ∈ Icc 0 1, ‖k t - (6 : ℝ) • p‖ ≤ d^3 / 4)
    (hR : 0 ≤ R) (hp : ‖p‖ = d^3)
    (h0 : ‖f 0‖ ≤ R^3) (h1 : ‖f 1‖ ≤ R^3)
    (h2 : ‖g 0‖ ≤ R^2*d) (h3 : ‖j 0‖ ≤ R*d^2) :
    d ≤ 4*R := by
  have hr := cubic_segment f g j k p _ hf hg hj hk
  have ha := norm_sub_norm_le (f 0 + g 0 + (1 / 2 : ℝ) • j 0 + p) (f 1)
  rw [norm_sub_rev] at ha
  have hb := norm_sub_le (f 0 + g 0 + (1 / 2 : ℝ) • j 0 + p) (f 0 + g 0 + (1 / 2 : ℝ) • j 0)
  rw [add_sub_cancel_left, hp] at hb
  have hc := norm_add_le (f 0 + g 0) ((1 / 2 : ℝ) • j 0)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] at hc
  apply cubic_radius _ _ hR
  linarith only [hr, ha, hb, hc, h0, h1, h2, h3, norm_add_le (f 0) (g 0)]

/-- The quadratic radius bound directly from derivatives on the segment. -/
theorem square_localisation (f g j : ℝ → E) (p : E) (d R : ℝ)
    (hf : ∀ t ∈ Icc 0 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 1, HasDerivAt g (j t) t)
    (hj : ∀ t ∈ Icc 0 1, ‖j t - (2 : ℝ) • p‖ ≤ d^2 / 4)
    (hR : 0 ≤ R) (hp : ‖p‖ = d^2)
    (h0 : ‖f 0‖ ≤ R^2) (h1 : ‖f 1‖ ≤ R^2) (h2 : ‖g 0‖ ≤ R*d) :
    d ≤ 4*R := by
  have hr := square_segment f g j p _ hf hg hj
  have ha := norm_sub_norm_le (f 0 + g 0 + p) (f 1)
  rw [norm_sub_rev] at ha
  have hb := norm_sub_le (f 0 + g 0 + p) (f 0 + g 0)
  rw [add_sub_cancel_left, hp] at hb
  apply square_radius _ _ hR
  linarith only [hr, ha, hb, h0, h1, h2, norm_add_le (f 0) (g 0)]

end Segment

end HarmonicPencil

#print axioms HarmonicPencil.polar_width
#print axioms HarmonicPencil.square_segment
#print axioms HarmonicPencil.cubic_segment
#print axioms HarmonicPencil.square_radius
#print axioms HarmonicPencil.cubic_radius
#print axioms HarmonicPencil.cubic_localisation
#print axioms HarmonicPencil.square_localisation
