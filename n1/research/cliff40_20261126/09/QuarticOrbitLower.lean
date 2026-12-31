import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite-law and algebraic obligations for the proposed score lower witness.
The actual physical score, response and variances are separate analytic
suppliers. No substitution of a pure-gauge law for the true normalized law. -/
namespace QuarticOrbitLower
open scoped BigOperators ComplexConjugate Matrix
variable {ι : Type*} [Fintype ι]

def mean (p : ι → ℝ) (f : ι → ℂ) : ℂ :=
  ∑ i, (p i : ℂ) * f i

noncomputable def variance (p : ι → ℝ) (f : ι → ℂ) : ℝ :=
  ∑ i, p i * ‖f i - mean p f‖^2

def scoreMoment (p X : ι → ℝ) (f : ι → ℂ) : ℂ :=
  ∑ i, ((p i * X i : ℝ) : ℂ) * f i

def fisher (p X : ι → ℝ) : ℝ :=
  ∑ i, p i * (X i)^2

theorem fisher_nonneg (p X : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ fisher p X :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

theorem variance_nonneg (p : ι → ℝ) (f : ι → ℂ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ variance p f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

/-- Exact centering of a real score under the same law. -/
theorem centered_score (p X : ι → ℝ) (f : ι → ℂ) (μ : ℂ)
    (hX : ∑ i, p i * X i = 0) :
    scoreMoment p X f = scoreMoment p X (fun i => f i - μ) := by
  have hzero : ∑ i, ((p i * X i : ℝ) : ℂ) = 0 := by
    calc
      _ = ((∑ i, p i * X i : ℝ) : ℂ) := (map_sum Complex.ofRealHom (fun i => p i * X i) Finset.univ).symm
      _ = 0 := by rw [hX, Complex.ofReal_zero]
  unfold scoreMoment
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero]

/-- Cauchy--Schwarz for complex tests and a centered real score under any
finite nonnegative law; when p sums to one, μ=mean p f is the true mean.
No real-valued test assumption and no absolute-valued Grassmann variance. -/
theorem complex_score_cauchy (p X : ι → ℝ) (f : ι → ℂ)
    (hp : ∀ i, 0 ≤ p i)
    (hX : ∑ i, p i * X i = 0) :
    ‖scoreMoment p X f‖^2 ≤ variance p f * fisher p X := by
  rw [centered_score p X f (mean p f) hX]
  unfold scoreMoment
  have htri : ‖∑ i, (↑(p i * X i) : ℂ) * (f i - mean p f)‖ ≤
      ∑ i, p i * |X i| * ‖f i - mean p f‖ := by
    simpa [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg, hp] using
      norm_sum_le Finset.univ (fun i => (↑(p i * X i) : ℂ) * (f i - mean p f))
  have hs : 0 ≤ ∑ i, p i * |X i| * ‖f i - mean p f‖ :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hp i) (abs_nonneg _)) (norm_nonneg _)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (R := ℝ) (ι := ι) Finset.univ
      (r := fun i => p i * |X i| * ‖f i - mean p f‖)
      (f := fun i => p i * ‖f i - mean p f‖^2)
      (g := fun i => p i * (X i)^2)
      (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
      (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
      (fun i _ => by
        rw [mul_pow, mul_pow, sq_abs]
        ring_nf
        exact le_rfl)
  exact ((sq_le_sq₀ (norm_nonneg _) hs).2 htri).trans hcs

/-- Abstract product-to-variance step; no division by a score norm that
might vanish.  The positive upper Fisher bound is the only denominator. -/
theorem fisher_variance_lower (v b c betaP : ℝ) (hv : 0 ≤ v)
    (hb : b ≤ 8*betaP) (hbp : 0 < betaP)
    (hc : c^2 ≤ v*b) :
    c^2/(8*betaP) ≤ v := by
  apply (div_le_iff₀ (by positivity : 0 < 8*betaP)).2
  exact hc.trans (mul_le_mul_of_nonneg_left hb hv)

/-- Same-law finite score estimate at the actual numerator/Fisher constants. -/
theorem finite_fisher_lower (p X : ι → ℝ) (f : ι → ℂ)
    (c betaP : ℝ) (hc : 0 ≤ c) (hbp : 0 < betaP)
    (hp : ∀ i, 0 ≤ p i) (hX : ∑ i, p i * X i = 0)
    (hresponse : c ≤ ‖scoreMoment p X f‖)
    (hF : fisher p X ≤ 8*betaP) :
    c^2/(8*betaP) ≤ variance p f := by
  apply fisher_variance_lower (variance p f) (fisher p X) c betaP
    (variance_nonneg p f hp) hF hbp
  exact ((sq_le_sq₀ hc (norm_nonneg _)).2 hresponse).trans
    (complex_score_cauchy p X f hp hX)

/-- The B-paired quaternionic two-by-two block has a real nonnegative
determinant equal to the sum of its two component moduli squared. -/
theorem paired_det (f d : ℂ) :
    (!![f, d; -conj d, conj f]).det = ((‖f‖^2 + ‖d‖^2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add, Complex.mul_conj,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.ofReal_add]

theorem paired_det_re_nonneg (f d : ℂ) :
    0 ≤ (!![f, d; -conj d, conj f]).det.re := by
  rw [paired_det, Complex.ofReal_re]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Ordering the four exterior coordinates as the two first-block
coordinates followed by the two second-block coordinates, the coefficient
of one-half the square of the cross bilinear is MINUS the determinant.
The signed coefficient itself, not an absolute sum of individual products,
is needed prior to a common projection. -/
theorem signed_exterior_coeff (f d : ℂ) :
    -(f * conj f) + d * (-conj d) =
      -((‖f‖^2 + ‖d‖^2 : ℝ) : ℂ) := by
  rw [← paired_det, Matrix.det_fin_two_of]
  ring

/-- A strictly positive bound survives subtraction of a smaller absolute
error regardless of the sign of that error. -/
theorem positive_minus_small (v e L : ℝ) (hL : 0 < L)
    (hv : L ≤ v) (he : |e| ≤ L/2) :
    0 < v + e := by
  have h : -L/2 ≤ e := by
    linarith [(abs_le.mp he).1]
  linarith

theorem fisher_lower_minus_error (v e c betaP : ℝ) (hc : 0 < c)
    (hbp : 0 < betaP) (hv : c^2/(8*betaP) ≤ v)
    (he : |e| ≤ c^2/(16*betaP)) :
    0 < v + e := by
  have hL : 0 < c^2/(8*betaP) := div_pos (pow_pos hc _) (by positivity)
  apply positive_minus_small v e (c^2/(8*betaP)) hL hv
  have hEq : c^2 / (8*betaP)/2 = c^2/(16*betaP) := by ring
  rwa [hEq]

section FullBlock
open Matrix

/-- Four independent indices, ordered to keep the two color-block pairs.
No skew-symmetry condition on the cross block F is required. -/
def fullDirect (B F : Matrix ι ι ℂ) : ℂ :=
  ∑ i, ∑ k, ∑ j, ∑ l, F i j * F k l * B i k * B j l

def fullCrossed (B F : Matrix ι ι ℂ) : ℂ :=
  ∑ i, ∑ k, ∑ j, ∑ l, F i l * F k j * B i k * B j l

/-- Contracting the paired quaternionic block against B in both indices
gives its full squared Frobenius norm.  This uses the literal transpose,
and the reality condition is checked entrywise. -/
theorem full_quaternion_contraction (B F : Matrix ι ι ℂ)
    (hF : ∀ i j, (B*F*Bᵀ) i j = conj (F i j)) :
    fullDirect B F = ((∑ i, ∑ j, ‖F i j‖^2 : ℝ) : ℂ) := by
  have hh (i j : ι) : (B*F*Bᵀ) i j =
      ∑ k, ∑ l, F k l * B i k * B j l := by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  calc
    fullDirect B F = ∑ i, ∑ j, ∑ k, ∑ l, F i j * F k l * B i k * B j l := by
      unfold fullDirect
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, F i j * (B*F*Bᵀ) i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hh, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ((∑ i, ∑ j, ‖F i j‖^2 : ℝ) : ℂ) := by
      simp_rw [hF, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change _ = Complex.ofRealHom (∑ i, ∑ j, ‖F i j‖^2)
      simp_rw [map_sum]
      rfl

/-- Swap the two SECOND-block indices.  The sole sign change is from B,
not from any presumed symmetry of F. -/
theorem crossed_is_negative (B F : Matrix ι ι ℂ)
    (hB : ∀ j l, B j l = -B l j) :
    fullCrossed B F = -fullDirect B F := by
  unfold fullCrossed fullDirect
  simp_rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [hB l j]
  ring

theorem crossed_minus_direct (B F : Matrix ι ι ℂ)
    (hB : ∀ j l, B j l = -B l j)
    (hF : ∀ i j, (B*F*Bᵀ) i j = conj (F i j)) :
    fullCrossed B F - fullDirect B F =
      -(2:ℂ) * ((∑ i, ∑ j, ‖F i j‖^2 : ℝ) : ℂ) := by
  rw [crossed_is_negative B F hB, full_quaternion_contraction B F hF]
  ring

/-- Full quartic contraction including its same-color diagonal term,
which is retained rather than assumed to vanish on all configurations. -/
theorem full_quartic_contraction (B A D F : Matrix ι ι ℂ)
    (hB : ∀ j l, B j l = -B l j)
    (hF : ∀ i j, (B*F*Bᵀ) i j = conj (F i j)) :
    (∑ i, ∑ k, ∑ j, ∑ l,
        (A i k * D j l - F i j * F k l + F i l * F k j) * B i k * B j l) =
      (∑ i, ∑ k, ∑ j, ∑ l, A i k * D j l * B i k * B j l)
        - (2:ℂ) * ((∑ i, ∑ j, ‖F i j‖^2 : ℝ) : ℂ) := by
  calc
    _ = (∑ i, ∑ k, ∑ j, ∑ l, A i k * D j l * B i k * B j l)
        - fullDirect B F + fullCrossed B F := by
      unfold fullDirect fullCrossed
      simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by rw [crossed_is_negative B F hB, full_quaternion_contraction B F hF]; ring

#print axioms full_quaternion_contraction
#print axioms crossed_is_negative
#print axioms crossed_minus_direct
#print axioms full_quartic_contraction
end FullBlock

omit [Fintype ι] in
/-- A contraction with at most 64 nonzero signed weights of modulus ≤1
and a positive lower magnitude must have at least one coefficient with
magnitude at least 1/64 of that bound. Repeated coefficient occurrences
may be represented by distinct indices of S. -/
theorem coefficient_from_sixtyfour (S : Finset ι) (w q : ι → ℂ) (a : ℝ)
    (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) (hcard : S.card ≤ 64)
    (ha : 0 < a)
    (hcontract : a ≤ ‖∑ i ∈ S, w i * q i‖) :
    ∃ i ∈ S, a/64 ≤ ‖q i‖ := by
  classical
  by_contra hn
  push Not at hn
  have hnonempty : S.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hcontract
    simp at hcontract
    linarith
  have hsum : (∑ i ∈ S, ‖q i‖) < ∑ i ∈ S, a/64 :=
    Finset.sum_lt_sum_of_nonempty hnonempty hn
  have hbound : (∑ i ∈ S, a/64) ≤ a := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (S.card : ℝ) ≤ 64 := by exact_mod_cast hcard
    have hp : 0 ≤ a/64 := by positivity
    calc
      _ ≤ 64 * (a/64) := mul_le_mul_of_nonneg_right hc hp
      _ = _ := by ring
  have htri : ‖∑ i ∈ S, w i * q i‖ ≤ ∑ i ∈ S, ‖q i‖ := by
    calc
      _ ≤ ∑ i ∈ S, ‖w i * q i‖ := norm_sum_le S (fun i => w i * q i)
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Complex.norm_mul]
        simpa using mul_le_mul_of_nonneg_right (hw i hi) (norm_nonneg (q i))
  linarith

#print axioms coefficient_from_sixtyfour

#print axioms centered_score
#print axioms complex_score_cauchy
#print axioms fisher_variance_lower
#print axioms finite_fisher_lower
#print axioms paired_det
#print axioms paired_det_re_nonneg
#print axioms signed_exterior_coeff
#print axioms positive_minus_small
#print axioms fisher_lower_minus_error
end QuarticOrbitLower
