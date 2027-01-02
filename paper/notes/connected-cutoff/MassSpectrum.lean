import MinorOverlap
import MinorGrade

/-! # One Gram spectrum for every comparison mass

The spectral frame is chosen for the massless Gram matrix. Its eigenvalues
lie in the closed unit interval, including possible exact zero modes.
-/
namespace Paper.Occupied
open YM.CF
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (h : Regular U)
include h

theorem mass_spectrum_norm :
    ∃ d : Component N → ℝ, (∀ i, 0 ≤ d i) ∧ (∀ i, d i ≤ 1) ∧
      ∀ m : ℝ, ‖gluinoIntegral cut U m 0‖ ^ 4 = ∏ i, (d i + (1-d i)*m^2) := by
  let X := star (overlap cut U) * overlap cut U
  have h0 : 0 ≤ X := star_mul_self_nonneg _
  have h1 : X ≤ 1 := overlap_gram_le cut U h
  obtain ⟨V,d,hX⟩ := spectral_exists X (IsSelfAdjoint.of_nonneg h0)
  have hd0 : 0 ≤ d := (spectral_le V 0 d).mp (by rw [spectral_zero, ← hX]; exact h0)
  have hd1 : d ≤ 1 := (spectral_le V d 1).mp (by rw [spectral_one, ← hX]; exact h1)
  refine ⟨d,hd0,hd1,fun m => ?_⟩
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

/-- The oriented integral is real for every real mass, including negative masses. -/
theorem mass_spectrum :
    ∃ d : Component N → ℝ, (∀ i, 0 ≤ d i) ∧ (∀ i, d i ≤ 1) ∧
      ∀ m : ℝ, (gluinoIntegral cut U m 0).re ^ 4 = ∏ i, (d i + (1-d i)*m^2) := by
  obtain ⟨d,h0,h1,e⟩ := mass_spectrum_norm cut U h
  refine ⟨d,h0,h1,fun m => ?_⟩
  have hr := Complex.conj_eq_iff_re.mp (gluino_real cut U h m)
  have hm := e m
  have h4 (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    rw [show 4 = 2*2 from rfl,pow_mul,sq_abs,← pow_mul]
  rw [← hr,Complex.norm_real,Real.norm_eq_abs,h4] at hm
  exact hm

theorem mass_norm_mono {m n : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n) (hn : n ≤ 1) :
    ‖gluinoIntegral cut U m 0‖ ≤ ‖gluinoIntegral cut U n 0‖ ∧
      ‖gluinoIntegral cut U n 0‖ ≤ 1 := by
  obtain ⟨d,h0,h1,e⟩ := mass_spectrum_norm cut U h
  have hmono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      ‖gluinoIntegral cut U a 0‖ ≤ ‖gluinoIntegral cut U b 0‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (norm_nonneg _)
    rw [e a,e b]
    exact Finset.prod_le_prod
      (fun i _ => add_nonneg (h0 i) (mul_nonneg (sub_nonneg.mpr (h1 i)) (sq_nonneg a)))
      (fun i _ => add_le_add_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) (sub_nonneg.mpr (h1 i))) _)
  refine ⟨hmono _ _ hm hmn, (hmono _ _ (hm.trans hmn) hn).trans_eq ?_⟩
  rw [gluinoIntegral,massive_one,mul_one,add_zero,div_self charge_ne,norm_one]

theorem mass_re_mono {m n : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n) (hn : n ≤ 1) :
    (gluinoIntegral cut U m 0).re ≤ (gluinoIntegral cut U n 0).re ∧
      (gluinoIntegral cut U n 0).re ≤ 1 := by
  have hr (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
      (gluinoIntegral cut U t 0).re = ‖gluinoIntegral cut U t 0‖ := by
    have hp : 0 ≤ gluinoIntegral cut U t 0 := by
      rcases ht.eq_or_lt with rfl | p
      · exact gluino_nonneg cut U h
      exact (gluino_pos cut U h p ht1).le
    exact congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hp)
  rw [hr m hm (hmn.trans hn),hr n (hm.trans hmn) hn]
  exact mass_norm_mono cut U h hm hmn hn

end
end Paper.Occupied
