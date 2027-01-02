import YM.CF.Fock.Volume

/-! # A bound for one exterior degree of a positive contraction

The squared moduli in one row of the second-quantized eigenbasis give
probabilities on subsets of the same cardinality. For a fixed subset, each
omitted eigenvalue of the massive operator contributes at least the squared
mass. No inverse or nonvanishing of a massless eigenvalue is required. -/
namespace Paper.Occupied
open YM.CF YM.CF.Fock
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
attribute [local instance] opCStarAlgebra

private theorem product_mass_bound {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1)
    {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (t : Finset n) :
    (m^2)^(Fintype.card n - t.card) * (∏ i ∈ t, d i) ≤
      ∏ i, (m^2 • (1 : n → ℝ) + (1-m^2) • d) i := by
  let e := m^2 • (1 : n → ℝ) + (1-m^2) • d
  have hms : 0 ≤ 1-m^2 := sub_nonneg.mpr (pow_le_one₀ hm.le hm1)
  have hmin (i : n) : m^2 ≤ e i := by
    simp only [e, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg hms (h0 i))
  have hsel (i : n) : d i ≤ e i := by
    simp only [e, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [show m^2 + (1-m^2)*d i = d i + m^2 * (1-d i) by ring]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg m) (sub_nonneg.mpr (h1 i)))
  calc
    _ = (∏ _i ∈ tᶜ, m^2) * (∏ i ∈ t, d i) := by
      rw [Finset.prod_const,Finset.card_compl]
    _ ≤ (∏ i ∈ tᶜ, e i) * (∏ i ∈ t, e i) := by
      exact mul_le_mul
        (Finset.prod_le_prod (fun _ _ => sq_nonneg m) (fun i _ => hmin i))
        (Finset.prod_le_prod (fun i _ => h0 i) (fun i _ => hsel i))
        (Finset.prod_nonneg fun i _ => h0 i)
        (Finset.prod_nonneg fun i _ => (sq_nonneg m).trans (hmin i))
    _ = _ := Finset.prod_compl_mul_prod t e

section Ordered
variable {n : Type*} [LinearOrder n] [Fintype n]

/-- Diagonal entry in the eigenbasis, with real probability weights. -/
theorem quant_spectral_diag_re (U : UNI n) (d : n → ℝ) (s : Finset n) :
    (quant (spectral U d) s s).re =
      ∑ t : Finset n, Complex.normSq (quant U.val s t) * ∏ i ∈ t, d i := by
  rw [spectral,quant_twist,quant_diag,twist_formula,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_diagonal,Matrix.star_apply,Complex.star_def,mul_right_comm,
      Complex.mul_conj,← Complex.ofReal_prod,← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

/-- For any positive contraction, the determinant at mass m controls the
massless principal minor with one factor of m² per omitted index. -/
theorem quant_grade_mass_bound (X : Op n) (h0 : 0 ≤ X) (h1 : X ≤ 1)
    {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (s : Finset n) :
    (m^2)^(Fintype.card n - s.card) * (quant X s s).re ≤
      ‖(m^2 • (1 : Op n) + (1-m^2) • X).det‖ := by
  obtain ⟨U,d,rfl⟩ := spectral_exists X (IsSelfAdjoint.of_nonneg h0)
  have hd0 : 0 ≤ d := (spectral_le U 0 d).mp (by rw [spectral_zero]; exact h0)
  have hd1 : d ≤ 1 := (spectral_le U d 1).mp (by rw [spectral_one]; exact h1)
  let e := m^2 • (1 : n → ℝ) + (1-m^2) • d
  have hu : (∑ t : Finset n, Complex.normSq (quant U.val s t)) = 1 := by
    simpa only [spectral_one,quant_one,Matrix.one_apply_eq,Complex.one_re,
      Pi.one_apply,Finset.prod_const_one,mul_one] using (quant_spectral_diag_re U 1 s).symm
  have hy : m^2 • (1 : Op n) + (1-m^2) • spectral U d = spectral U e := by
    unfold e
    rw [← spectral_add,← spectral_smul,← spectral_smul,spectral_one]
  have hdet : (spectral U e).det = ((∏ i, e i : ℝ) : ℂ) := by
    rw [spectral,twist_formula,Matrix.det_mul,Matrix.det_mul,mul_right_comm,
      ← Matrix.det_mul,show U.val * star U.val = 1 from U.property.2,
      Matrix.det_one,one_mul,Matrix.det_diagonal,Complex.ofReal_prod]
  rw [hy,hdet,quant_spectral_diag_re,Finset.mul_sum]
  calc
    _ ≤ ∑ t : Finset n, Complex.normSq (quant U.val s t) * (∏ i, e i) := by
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases h : s.card = t.card
      · rw [mul_left_comm,h]
        exact mul_le_mul_of_nonneg_left (product_mass_bound d hd0 hd1 hm hm1 t)
          (Complex.normSq_nonneg _)
      · simp [quant_grade U.val s t h]
    _ = ∏ i, e i := by rw [← Finset.sum_mul,hu,one_mul]
    _ ≤ _ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _

theorem minor_grade_bound (D : Op n) (hD : star D * D ≤ 1)
    {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (s : Finset n) :
    (m^2)^(Fintype.card n - s.card) * (quant (star D * D) s s).re ≤
      ‖(m^2 • (1 : Op n) + (1-m^2) • (star D * D)).det‖ :=
  quant_grade_mass_bound _ (star_mul_self_nonneg D) hD hm hm1 s
end Ordered

/-- Order-free version using the determinant of the principal block
extended by the identity on its complement. -/
theorem principal_grade_bound {n : Type*} [Fintype n] [dec : DecidableEq n]
    (D : Op n) (hD : star D * D ≤ 1) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (s : Finset n) :
    (m^2)^(Fintype.card n - s.card) *
      (cutM s * (star D * D) * cutM s + (1-cutM s)).det.re ≤
      ‖(m^2 • (1 : Op n) + (1-m^2) • (star D * D)).det‖ := by
  letI ord : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  have he : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst dec
  have h := minor_grade_bound D hD hm hm1 s
  rw [principal,padded] at h
  exact h

end
end Paper.Occupied
