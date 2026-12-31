import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Finite-dimensional algebra needed for a retained quadratic perturbation.
The norm below is the physical Euclidean norm squared, NOT the default Pi norm.
All component and volume indices may be included in the finite type. -/
namespace RetainedNextPin
open scoped BigOperators ComplexConjugate

variable {ι : Type*} [Fintype ι]

noncomputable def vecSq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def act (A : Matrix ι ι ℂ) (v : ι → ℂ) : ι → ℂ :=
  fun i => ∑ j, A i j * v j

def energy (v w : ι → ℂ) : ℝ := ∑ i, ((conj (v i)) * w i).re

theorem vecSq_nonneg (v : ι → ℂ) : 0 ≤ vecSq v := by
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

/-- Norm-skew symmetry suffices to turn absolute row bounds into column bounds. -/
theorem normSymm_columns (A : Matrix ι ι ℂ) (d : ℝ)
    (hs : ∀ i j, ‖A i j‖ = ‖A j i‖)
    (hr : ∀ i, ∑ j, ‖A i j‖ ≤ d) :
    ∀ j, ∑ i, ‖A i j‖ ≤ d := by
  intro j
  calc
    _ = ∑ i, ‖A j i‖ := Finset.sum_congr rfl (fun i _ => hs i j)
    _ ≤ _ := hr j

theorem skew_columns (A : Matrix ι ι ℂ) (d : ℝ)
    (hs : ∀ i j, A i j = -A j i)
    (hr : ∀ i, ∑ j, ‖A i j‖ ≤ d) :
    ∀ j, ∑ i, ‖A i j‖ ≤ d := by
  apply normSymm_columns A d _ hr
  intro i j
  rw [hs i j, norm_neg]

/-- Finite complex Schur test, in squared Euclidean vector norm. -/
theorem schur_sq (A : Matrix ι ι ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hr : ∀ i, ∑ j, ‖A i j‖ ≤ d)
    (hc : ∀ j, ∑ i, ‖A i j‖ ≤ d) (v : ι → ℂ) :
    vecSq (act A v) ≤ d^2 * vecSq v := by
  have hrow (i : ι) : ‖act A v i‖^2 ≤ d * ∑ j, ‖A i j‖ * ‖v j‖^2 := by
    have htri : ‖act A v i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
      simpa [act, Complex.norm_mul] using norm_sum_le Finset.univ (fun j => A i j * v j)
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (R := ℝ) (ι := ι) Finset.univ
      (r := fun j => ‖A i j‖ * ‖v j‖)
      (f := fun j => ‖A i j‖)
      (g := fun j => ‖A i j‖ * ‖v j‖^2)
      (fun j _ => norm_nonneg _)
      (fun j _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
      (fun j _ => by ring_nf; exact le_rfl)
    have hs0 : 0 ≤ ∑ j, ‖A i j‖ * ‖v j‖ := Finset.sum_nonneg fun j _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hs1 : 0 ≤ ∑ j, ‖A i j‖ * ‖v j‖^2 := Finset.sum_nonneg fun j _ =>
      mul_nonneg (norm_nonneg _) (sq_nonneg _)
    exact ((sq_le_sq₀ (norm_nonneg _) hs0).2 htri).trans
      (hcs.trans (mul_le_mul_of_nonneg_right (hr i) hs1))
  calc
    vecSq (act A v) ≤ ∑ i, d * ∑ j, ‖A i j‖ * ‖v j‖^2 :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = d * ∑ j, (∑ i, ‖A i j‖) * ‖v j‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
    _ ≤ d * ∑ j, d * ‖v j‖^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)) hd
    _ = d^2 * vecSq v := by rw [← Finset.mul_sum]; unfold vecSq; ring

theorem skew_schur_sq (A : Matrix ι ι ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hs : ∀ i j, A i j = -A j i)
    (hr : ∀ i, ∑ j, ‖A i j‖ ≤ d) (v : ι → ℂ) :
    vecSq (act A v) ≤ d^2 * vecSq v :=
  schur_sq A d hd hr (skew_columns A d hs hr) v

/-- Includes multiplication by the actual Majorana charge-conjugation signed
permutation (whose entries have modulus one). -/
theorem phased_permutation_sq (e : ι ≃ ι) (s : ι → ℂ)
    (hs : ∀ i, ‖s i‖ = 1) (v : ι → ℂ) :
    vecSq (fun i => s i * v (e i)) = vecSq v := by
  unfold vecSq
  simp_rw [Complex.norm_mul, hs, one_mul]
  exact e.sum_comp (fun i => ‖v i‖^2)

/-- Any left isometry, in particular the inverse charge conjugation matrix,
preserves the Schur operator certificate. -/
theorem schur_left_iso_sq (A : Matrix ι ι ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hs : ∀ i j, A i j = -A j i)
    (hr : ∀ i, ∑ j, ‖A i j‖ ≤ d)
    (U : (ι → ℂ) → (ι → ℂ)) (hU : ∀ v, vecSq (U v) = vecSq v)
    (v : ι → ℂ) :
    vecSq (U (act A v)) ≤ d^2 * vecSq v := by
  rw [hU]
  exact skew_schur_sq A d hd hs hr v

/-- Converts a squared norm bound into the required lower numerical-range
bound. No Hermiticity is assumed for the perturbation. -/
theorem energy_perturbation (v w : ι → ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hw : vecSq w ≤ d^2 * vecSq v) :
    -(d * vecSq v) ≤ energy v w := by
  have hsum : 0 ≤ ∑ i, ‖v i‖ * ‖w i‖ := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
    (fun i => ‖v i‖) (fun i => ‖w i‖)
  have hprod : (∑ i, ‖v i‖ * ‖w i‖)^2 ≤ (d * vecSq v)^2 := by
    calc
      _ ≤ vecSq v * vecSq w := hc
      _ ≤ vecSq v * (d^2 * vecSq v) := mul_le_mul_of_nonneg_left hw (vecSq_nonneg v)
      _ = _ := by ring
  have hh := (sq_le_sq₀ hsum (mul_nonneg hd (vecSq_nonneg v))).1 hprod
  calc
    -(d * vecSq v) ≤ -(∑ i, ‖v i‖ * ‖w i‖) := neg_le_neg hh
    _ = ∑ i, -(‖v i‖ * ‖w i‖) := by rw [Finset.sum_neg_distrib]
    _ ≤ energy v w := Finset.sum_le_sum fun i _ => by
      have hi := (abs_le.mp (Complex.abs_re_le_norm (conj (v i) * w i))).1
      simpa [Complex.norm_mul, Complex.norm_conj] using hi

theorem energy_add (v a b : ι → ℂ) :
    energy v (fun i => a i + b i) = energy v a + energy v b := by
  unfold energy
  simp_rw [mul_add, Complex.add_re, Finset.sum_add_distrib]

theorem energy_mass (v : ι → ℂ) (m : ℝ) :
    energy v (fun i => (m : ℂ) * v i) = m * vecSq v := by
  unfold energy vecSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_two, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Accretive perturbation, retaining a signed (possibly negative) mass.
The matrix $A_0$ may include any pin with its own unperturbed gap $g$. -/
theorem signed_mass_gap (v ref err : ι → ℂ) (g d m : ℝ)
    (hd : 0 ≤ d)
    (href : g * vecSq v ≤ energy v ref)
    (herr : vecSq err ≤ d^2 * vecSq v) :
    (g + m - d) * vecSq v ≤
      energy v (fun i => ref i + (m : ℂ) * v i + err i) := by
  rw [energy_add v (fun i => ref i + (m : ℂ) * v i) err, energy_add, energy_mass]
  have he := energy_perturbation v err d hd herr
  linarith

theorem signed_window_gap (v ref err : ι → ℂ) (g d m h : ℝ)
    (hd : 0 ≤ d) (hm : |m| ≤ h)
    (href : g * vecSq v ≤ energy v ref)
    (herr : vecSq err ≤ d^2 * vecSq v) :
    (g - h - d) * vecSq v ≤
      energy v (fun i => ref i + (m : ℂ) * v i + err i) := by
  have hg := signed_mass_gap v ref err g d m hd href herr
  have hm' : -h ≤ m := (abs_le.mp hm).1
  exact (mul_le_mul_of_nonneg_right (by linarith : g-h-d ≤ g+m-d)
    (vecSq_nonneg v)).trans hg

/-- A reserve beyond the signed mass window gives a strict accretivity margin
on every nonzero physical vector. -/
theorem strict_signed_window_gap (v ref err : ι → ℂ) (g d m h : ℝ)
    (hd : 0 ≤ d) (hm : |m| ≤ h) (hr : h+d < g)
    (hv : 0 < vecSq v)
    (href : g * vecSq v ≤ energy v ref)
    (herr : vecSq err ≤ d^2 * vecSq v) :
    0 < energy v (fun i => ref i + (m : ℂ) * v i + err i) :=
  (mul_pos (by linarith : 0 < g-h-d) hv).trans_le
    (signed_window_gap v ref err g d m h hd hm href herr)

/-- The mass dependence of the reference Schur operator is generally not
a scalar shift. Treat it as a separate norm-bounded perturbation. -/
theorem two_error_gap (v ref massErr chartErr : ι → ℂ) (g d₁ d₂ : ℝ)
    (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (href : g * vecSq v ≤ energy v ref)
    (hm : vecSq massErr ≤ d₁^2 * vecSq v)
    (hc : vecSq chartErr ≤ d₂^2 * vecSq v) :
    (g-d₁-d₂) * vecSq v ≤
      energy v (fun i => ref i + massErr i + chartErr i) := by
  rw [energy_add v (fun i => ref i + massErr i) chartErr, energy_add]
  have hm' := energy_perturbation v massErr d₁ h₁ hm
  have hc' := energy_perturbation v chartErr d₂ h₂ hc
  linarith

theorem quarter_gap (v ref massErr chartErr : ι → ℂ) (g : ℝ)
    (hg : 0 ≤ g)
    (href : g * vecSq v ≤ energy v ref)
    (hm : vecSq massErr ≤ (g/2)^2 * vecSq v)
    (hc : vecSq chartErr ≤ (g/4)^2 * vecSq v) :
    (g/4) * vecSq v ≤
      energy v (fun i => ref i + massErr i + chartErr i) := by
  have h := two_error_gap v ref massErr chartErr g (g/2) (g/4)
    (by linarith) (by linarith) href hm hc
  convert h using 2 <;> ring

#print axioms two_error_gap
#print axioms quarter_gap

#print axioms normSymm_columns
#print axioms skew_columns
#print axioms schur_sq
#print axioms skew_schur_sq
#print axioms phased_permutation_sq
#print axioms schur_left_iso_sq
#print axioms energy_perturbation
#print axioms energy_mass
#print axioms signed_mass_gap
#print axioms signed_window_gap
#print axioms strict_signed_window_gap

end RetainedNextPin
