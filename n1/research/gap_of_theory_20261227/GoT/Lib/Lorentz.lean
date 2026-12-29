import GoT.Compat
import GoT.Lib.Terms

/-!
# Lorentz maps on points and momenta

Group law, invariance of the Minkowski form `mdot`, `lorE A` as a continuous linear equivalence, and
a boost that brings a momentum of small mass to small energy. From the proof of `CutToGap`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform Manifold
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.Lorentz

open PoincareRep

/-! ## The symbol is a Fourier transform -/

/-- The Minkowski form. -/
def mdot (x p : E4) : ℝ := x 0 * p 0 - ∑ k : Fin 3, x k.succ * p k.succ

theorem symbol_eq (f : Test) (p : E4) : symbol f p = ∫ x, f x * cexp (I * (mdot x p : ℂ)) := rfl

def scl (μ : Fin 4) : ℝ := if μ = 0 then -(2 * Real.pi)⁻¹ else (2 * Real.pi)⁻¹

theorem scl_ne (μ) : scl μ ≠ 0 := by
  have := Real.pi_pos.ne'
  unfold scl
  split <;> simp [this]

/-- Momentum in the convention of the Fourier transform. -/
def freq : E4 ≃L[ℝ] E4 := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun p => (WithLp.equiv 2 _).symm fun μ => scl μ * p μ
    invFun := fun p => (WithLp.equiv 2 _).symm fun μ => (scl μ)⁻¹ * p μ
    map_add' := fun x y => by ext μ; simp [mul_add]
    map_smul' := fun c x => by ext μ; simp; ring
    left_inv := fun x => by ext μ; simp [scl_ne]
    right_inv := fun x => by ext μ; simp [scl_ne] }

theorem freq_apply (p : E4) (μ) : freq p μ = scl μ * p μ := rfl

theorem symbol_fourier (f : Test) (p : E4) : symbol f p = 𝓕 f (freq p) := by
  rw [symbol_eq, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  have : (-2 * Real.pi * ⟪x, freq p⟫_ℝ) = mdot x p := by
    have := Real.pi_pos.ne'
    simp only [mdot, PiLp.inner_apply, freq_apply, scl, Fin.sum_univ_succ]
    simp
    field_simp
    ring
  rw [this]; ring

/-- The test function with a given symbol. -/
def inv : Test →L[ℂ] Test :=
  (FourierTransform.fourierInvCLM ℂ Test).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq.symm)

theorem symbol_inv (G : Test) : symbol (inv G) = G := by
  funext p
  rw [symbol_fourier]
  simp [inv]

/-- The symbol of a test function is a test function. -/
def sym (f : Test) : Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ freq (𝓕 f)

theorem sym_apply (f : Test) : (sym f : E4 → ℂ) = symbol f :=
  funext fun p => (symbol_fourier f p).symm

theorem eq_zero_of_symbol {f : Test} (h : symbol f = 0) : f = 0 := by
  have : 𝓕 f = 0 := by
    ext w
    have := congrFun h (freq.symm w)
    rwa [symbol_fourier, freq.apply_symm_apply] at this
  have k : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
  rw [← k, this]
  exact map_zero (FourierTransform.fourierInvCLM ℂ Test)

/-! ## Boosts -/

theorem mink_entries (x : E4) : mink x 0 0 = ((x 0 + x 3 : ℝ) : ℂ) ∧ mink x 1 1 = ((x 0 - x 3 : ℝ) : ℂ) ∧
    mink x 0 1 = ⟨x 1, -x 2⟩ ∧ mink x 1 0 = ⟨x 1, x 2⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [mink, pauli, Fin.sum_univ_four, Complex.ext_iff]
  ring

theorem det_mink (x : E4) : (mink x).det = ((x 0 ^ 2 - spaceSq x : ℝ) : ℂ) := by
  obtain ⟨a, b, c, d⟩ := mink_entries x
  rw [Matrix.det_fin_two, a, b, c, d]
  apply Complex.ext <;> simp [spaceSq, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, -ofReal_add, -ofReal_sub] 
  · ring
  · ring

theorem lorentz_sq (A : SL2) (x : E4) :
    lorentz A x 0 ^ 2 - spaceSq (lorentz A x) = x 0 ^ 2 - spaceSq x := by
  have := det_mink (lorentz A x)
  rw [mink_lorentz, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, A.2, det_mink] at this
  simp only [star_one, one_mul, mul_one] at this
  exact_mod_cast this.symm

theorem mdot_pol (x p : E4) : mdot x p = (((x + p) 0 ^ 2 - spaceSq (x + p)) -
    (x 0 ^ 2 - spaceSq x) - (p 0 ^ 2 - spaceSq p)) / 2 := by
  simp [mdot, spaceSq, Fin.sum_univ_three]
  ring

theorem mdot_lorentz (A : SL2) (x p : E4) : mdot (lorentz A x) (lorentz A p) = mdot x p := by
  rw [mdot_pol, ← map_add, lorentz_sq, lorentz_sq, lorentz_sq, ← mdot_pol]

theorem mink_inj {x y : E4} (h : mink x = mink y) : x = y := by
  obtain ⟨a, b, c, d⟩ := mink_entries x
  obtain ⟨a', b', c', d'⟩ := mink_entries y
  rw [h] at a b c d
  have a := ofReal_injective (a'.symm.trans a)
  have b := ofReal_injective (b'.symm.trans b)
  have c := Complex.ext_iff.mp (c'.symm.trans c)
  have c1 : y 1 = x 1 := c.1
  have c2 : -y 2 = -x 2 := c.2
  ext i
  fin_cases i <;> simp <;> linarith

theorem lorentz_mul (A B : SL2) (x : E4) : lorentz A (lorentz B x) = lorentz (A * B) x := by
  apply mink_inj
  rw [mink_lorentz, mink_lorentz, mink_lorentz, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem lorentz_one (x : E4) : lorentz 1 x = x := by
  apply mink_inj
  rw [mink_lorentz]; simp

/-- The Lorentz map as an equivalence. -/
def lorE (A : SL2) : E4 ≃L[ℝ] E4 := LinearEquiv.toContinuousLinearEquiv
  (LinearEquiv.ofLinear (lorentz A) (lorentz A⁻¹)
    (by ext1 x; simp [lorentz_mul, lorentz_one]) (by ext1 x; simp [lorentz_mul, lorentz_one]))

theorem lorE_apply (A : SL2) (x : E4) : lorE A x = lorentz A x := rfl

theorem lorentz_time (A : SL2) (x : E4) :
    ((2 * lorentz A x 0 : ℝ) : ℂ) = (A.1 * mink x * A.1ᴴ) 0 0 + (A.1 * mink x * A.1ᴴ) 1 1 := by
  obtain ⟨a, b, -, -⟩ := mink_entries (lorentz A x)
  rw [← mink_lorentz, a, b]
  push_cast; ring

/-- Each momentum of the cone with mass below `d` has energy below `d` in some frame. -/
theorem exists_boost {d : ℝ} (hd : 0 < d) {p : E4} (h0 : 0 ≤ p 0) (hc : spaceSq p ≤ p 0 ^ 2)
    (hm : p 0 ^ 2 - spaceSq p < d ^ 2) : ∃ A : SL2, lorentz A p 0 < d := by
  obtain ⟨a, b, c, e⟩ := mink_entries p
  have sq : spaceSq p = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
    simp [spaceSq, Fin.sum_univ_three]
  have n0 : 0 ≤ p 0 - p 3 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  have m0 : 0 ≤ p 0 + p 3 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  rcases n0.eq_or_lt with n | npos
  · -- a light ray along the third axis
    obtain ⟨k, k0, hk⟩ : ∃ k : ℝ, 0 < k ∧ k ^ 2 * (p 0 + p 3) < 2 * d := by
      refine ⟨√(d / (p 0 + p 3 + 1)), by positivity, ?_⟩
      rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have kc : (k : ℂ) ≠ 0 := by exact_mod_cast k0.ne'
    let A : SL2 := ⟨!![(k : ℂ), 0; 0, (k : ℂ)⁻¹], by simp [Matrix.det_fin_two, kc]⟩
    refine ⟨A, ?_⟩
    have t := lorentz_time A p
    generalize lorentz A p 0 = q at t ⊢
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, a, b, ← n, A] at t
    simp at t
    have t' : 2 * q = k * (p 0 + p 3) * k := by
      apply ofReal_injective
      push_cast
      linear_combination t
    nlinarith
  · set D := p 0 ^ 2 - spaceSq p with hD
    have D0 : 0 ≤ D := by linarith
    obtain ⟨s, s0, h1, h2⟩ : ∃ s : ℝ, 0 < s ∧ D ≤ s ^ 2 ∧ s < d := by
      have : √D < d := (Real.sqrt_lt' hd).mpr hm
      refine ⟨(√D + d) / 2, by positivity, ?_, by linarith⟩
      nlinarith [Real.sq_sqrt D0, Real.sqrt_nonneg D]
    set k := √((p 0 - p 3) / s) with hk
    have k0 : 0 < k := by positivity
    have kk : k ^ 2 = (p 0 - p 3) / s := Real.sq_sqrt (by positivity)
    have kc : (k : ℂ) ≠ 0 := by exact_mod_cast k0.ne'
    set n := p 0 - p 3 with hn
    have nc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by linarith)
    let A : SL2 := ⟨!![(k : ℂ), -(k : ℂ) * ⟨p 1, -p 2⟩ / n; 0, (k : ℂ)⁻¹], by
      simp [Matrix.det_fin_two, kc]⟩
    refine ⟨A, ?_⟩
    have t := lorentz_time A p
    have st : star (⟨p 1, -p 2⟩ : ℂ) = ⟨p 1, p 2⟩ := by apply Complex.ext <;> simp
    have zz : (⟨p 1, -p 2⟩ : ℂ) * ⟨p 1, p 2⟩ = ((p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, -ofReal_add, -ofReal_pow] <;> ring
    have t' : (2 * lorentz A p 0 : ℝ) = (k : ℂ) ^ 2 * ((D : ℂ) / n) + n / (k : ℂ) ^ 2 := by
      rw [t]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, a, b, c, e, A]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, star_div₀, star_mul', star_neg, star_zero, star_inv₀, st]
      have sr (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r
      simp only [sr]
      have hD' : (D : ℂ) = ((p 0 + p 3 : ℝ) : ℂ) * n - ((p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ) := by
        rw [hD, sq, hn]; push_cast; ring
      push_cast [-ofReal_add, -ofReal_sub] at hD' zz
      rw [hD', ← zz]
      field_simp
      ring
    have t'' : 2 * lorentz A p 0 = k ^ 2 * (D / n) + n / k ^ 2 := by
      generalize lorentz A p 0 = q at t' ⊢
      exact_mod_cast t'
    rw [kk] at t''
    have : n / s * (D / n) + n / (n / s) = D / s + s := by field_simp <;> ring
    rw [this] at t''
    have : D / s ≤ s := by rw [div_le_iff₀ s0]; nlinarith
    linarith

/-- Change of variables in an integral over space-time. -/
theorem integral_lin {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E4 ≃L[ℝ] E4) :
    ∃ J : ℝ, J ≠ 0 ∧ ∀ G : E4 → F, ∫ x, G (e x) = J • ∫ x, G x := by
  have d : LinearMap.det (e.toLinearEquiv : E4 →ₗ[ℝ] E4) ≠ 0 := e.toLinearEquiv.isUnit_det'.ne_zero
  refine ⟨|(LinearMap.det (e.toLinearEquiv : E4 →ₗ[ℝ] E4))⁻¹|, by simpa using d, fun G => ?_⟩
  have m := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E4) d
  have := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map (μ := volume) G
  change ∫ x, G (e x) = _
  refine this.symm.trans ?_
  change ∫ x, G x ∂(Measure.map (e.toLinearEquiv : E4 →ₗ[ℝ] E4) volume) = _
  rw [m, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

end GoT.Lorentz
