import MassLaw
import MassPrefix

/-! # Unregularized amplitudes from low mass coefficients

Keep the diagonalizing frame of the massless Gram operator throughout.
The complement of a principal minor specifies how many factors need a
nonconstant term. A fourth root returns the bound in Pfaffian normalization.
-/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Polynomial
open scoped MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (h : Regular U)
include h

private theorem mass_frame_polynomial (V : UNI (Component N)) (d : Component N → ℝ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hX : star (overlap cut U) * overlap cut U = spectral V d) :
    massPoly cut U ^ 4 = ∏ i, (C (d i) + C (1-d i)*X^2) := by
  apply Polynomial.funext
  intro m
  simp only [eval_pow,massPoly_eval,eval_prod,eval_add,eval_C,eval_mul,eval_X]
  have hr := Complex.conj_eq_iff_re.mp (gluino_real cut U h m)
  have h4 (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    rw [show 4 = 2*2 from rfl,pow_mul,sq_abs,← pow_mul]
  rw [← h4,← Real.norm_eq_abs,← Complex.norm_real,hr]
  let e := fun i => d i + (1-d i)*m^2
  have he : e = m^2 • (1 : Component N → ℝ) + (1-m^2) • d := by
    funext i
    simp only [e,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
    ring
  have hy : star (massive cut U m) * massive cut U m = spectral V e := by
    rw [massive_gram cut U h,he,← spectral_add,← spectral_smul,← spectral_smul,spectral_one,← hX]
  have hdet : (spectral V e).det = ((∏ i, e i : ℝ) : ℂ) := by
    rw [spectral,twist_formula,Matrix.det_mul,Matrix.det_mul,mul_right_comm,
      ← Matrix.det_mul,show V.val * star V.val = 1 from V.property.2,
      Matrix.det_one,one_mul,Matrix.det_diagonal,Complex.ofReal_prod]
  rw [← massive_gram_det cut U h,hy,hdet,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (Finset.prod_nonneg (f := e) fun i _ =>
    add_nonneg (hd0 i) (mul_nonneg (sub_nonneg.mpr (hd1 i)) (sq_nonneg m)))

theorem quant_mass_prefix (s : Finset (Component N)) :
    (quant (star (overlap cut U) * overlap cut U) s s).re ≤
      (massPrefix (massPoly cut U) (2 * (Fintype.card (Component N) - s.card)))^4 := by
  let X := star (overlap cut U) * overlap cut U
  have h0 : 0 ≤ X := star_mul_self_nonneg _
  have h1 : X ≤ 1 := overlap_gram_le cut U h
  obtain ⟨V,d,hX⟩ := spectral_exists X (IsSelfAdjoint.of_nonneg h0)
  have hd0 : 0 ≤ d := (spectral_le V 0 d).mp (by rw [spectral_zero, ← hX]; exact h0)
  have hd1 : d ≤ 1 := (spectral_le V d 1).mp (by rw [spectral_one, ← hX]; exact h1)
  have hp := mass_frame_polynomial cut U h V d hd0 hd1 hX
  have hu : (∑ t : Finset (Component N), Complex.normSq (quant V.val s t)) = 1 := by
    simpa only [spectral_one,quant_one,Matrix.one_apply_eq,Complex.one_re,
      Pi.one_apply,Finset.prod_const_one,mul_one] using (quant_spectral_diag_re V 1 s).symm
  change (quant X s s).re ≤ _
  rw [hX,quant_spectral_diag_re]
  calc
    _ ≤ ∑ t : Finset (Component N), Complex.normSq (quant V.val s t) *
        (massPrefix (massPoly cut U) (2 * (Fintype.card (Component N) - s.card)))^4 := by
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases he : s.card = t.card
      · rw [he]
        exact mul_le_mul_of_nonneg_left
          (subset_gram_prefix d hd0 hd1 (massPoly_nonneg cut U h) hp t)
          (Complex.normSq_nonneg _)
      · simp [quant_grade V.val s t he]
    _ = _ := by rw [← Finset.sum_mul,hu,one_mul]

theorem amplitude_mass_prefix (w : List (Component N)) :
    ‖amplitude cut U (word w)‖ ≤ massPrefix (massPoly cut U) (2*w.length) := by
  have hb := massPrefix_nonneg (massPoly_nonneg cut U h) (2*w.length)
  rcases amplitude_minor cut U h w with hz | ⟨s,hs,hsq⟩
  · rwa [hz]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hb
  have e := quant_mass_prefix cut U h s
  rw [hs] at e
  exact hsq.trans e

end
end Paper.Occupied
