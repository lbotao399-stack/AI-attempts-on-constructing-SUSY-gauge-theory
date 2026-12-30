import LatticeDag.RealWords

/-!
# The vacuum integral of P and its pair are real

This holds on every finite lattice. Wherever the gauge weight is not zero, the bilinear `Auxiliary.plus` has real coefficients and is
fixed by the replacement of `RealWords`: its profile, its scalar `Z` and the mean value of A that it subtracts are real, and the spin
matrix `C P₊` commutes with `J`.
-/

noncomputable section
namespace LatticeDag.Xi

open MeasureTheory GoT LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01 LatticeDag.RealWords LatticeDag.Exchange
open scoped Matrix

set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] {P : Programme}

/-- The undivided integral of the pair of plus bilinears of P. -/
def pairInt (X : Auxiliary P) (i N : ℕ) : ℂ :=
  Magnetic.integral (P.tr.β i N) 0 fun U => X.plus i N X.f U * X.plus i N X.g U

/-! ## The bare bilinear -/

/-- The spin matrix of the bilinear. -/
theorem plus_matrix : chargeSpin * ((1 / 2 : ℂ) • (1 + gradingSpin)) = !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  have h : (1 / 2 : ℂ) • (1 + gradingSpin) = Matrix.diagonal ![1, 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gradingSpin, Matrix.one_apply] <;> norm_num
  have h' : chargeSpin = !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chargeSpin, spinJ, gradingSpin, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [h, h']
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp

theorem plus_sum {A : Type*} [Ring A] [Algebra ℂ A] (η : Fin 4 → Fin 3 → A) :
    ∑ α, ∑ β, ∑ a, (!![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℂ) α β • (η α a * η β a) =
      ∑ a, (η 1 a * η 0 a - η 0 a * η 1 a) := by
  simp only [← Finset.smul_sum]
  simp only [Fin.sum_univ_four (f := fun α : Fin 4 => _)]
  simp [Finset.sum_sub_distrib]
  abel

theorem plus_simple (φ : Raw →ₐ[ℂ] Obs n) : φ plusRaw = (1 / 2 : ℂ) • ∑ a : Fin 3,
    (φ (FreeAlgebra.ι ℂ (Letter.gluino [] 1, a)) * φ (FreeAlgebra.ι ℂ (Letter.gluino [] 0, a)) -
      φ (FreeAlgebra.ι ℂ (Letter.gluino [] 0, a)) * φ (FreeAlgebra.ι ℂ (Letter.gluino [] 1, a))) := by
  unfold plusRaw
  rw [plus_matrix, map_smul]
  congr 1
  simp only [map_sum, map_smul, map_mul]
  exact plus_sum fun α a => φ (FreeAlgebra.ι ℂ (Letter.gluino [] α, a))

theorem plus_real (φ : Raw →ₐ[ℂ] Obs n) (h0 : ∀ a, φ (FreeAlgebra.ι ℂ (Letter.gluino [] 0, a)) ∈ realPart n)
    (h1 : ∀ a, φ (FreeAlgebra.ι ℂ (Letter.gluino [] 1, a)) ∈ realPart n)
    (t0 : ∀ a, turnJ (φ (FreeAlgebra.ι ℂ (Letter.gluino [] 0, a))) = -φ (FreeAlgebra.ι ℂ (Letter.gluino [] 1, a)))
    (t1 : ∀ a, turnJ (φ (FreeAlgebra.ι ℂ (Letter.gluino [] 1, a))) = φ (FreeAlgebra.ι ℂ (Letter.gluino [] 0, a))) :
    φ plusRaw ∈ RealWord n := by
  rw [plus_simple, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  refine realWord_smul _ (sum_mem fun a _ => realWord_iff.2 ⟨sub_mem (mul_mem (h1 a) (h0 a)) (mul_mem (h0 a) (h1 a)), ?_⟩)
  rw [map_sub, map_mul, map_mul, t0, t1, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub]

theorem realPart_smul (r : ℝ) {O : Obs n} (h : O ∈ realPart n) : (r : ℂ) • O ∈ realPart n := by
  have := (realPart n).smul_mem h r
  rwa [← algebraMap_smul ℂ r O] at this

/-- A row of gluinos with real coefficients in place of the two plus letters. -/
theorem plus_rows (φ : Raw →ₐ[ℂ] Obs n) (c : ℝ) (x : Site n) (v : Fin 3 → Fin 3 → ℝ)
    (h : ∀ α a, φ (FreeAlgebra.ι ℂ (Letter.gluino [] α, a)) = (c : ℂ) • ∑ b, (v a b : ℂ) • FreeAlgebra.ι ℂ ((x, α, b) : Slot n)) :
    φ plusRaw ∈ RealWord n := by
  have m : ∀ α a, φ (FreeAlgebra.ι ℂ (Letter.gluino [] α, a)) ∈ realPart n := fun α a => by
    rw [h]
    exact realPart_smul _ (sum_mem fun b _ => realPart_smul _ (Algebra.subset_adjoin ⟨_, rfl⟩))
  refine plus_real φ (m 0) (m 1) (fun a => ?_) fun a => ?_ <;>
    simp only [h, map_smul, map_sum, turnJ_ι] <;> simp [sgn, partner]

theorem row_one (i : Slot n) : LatticeGap.row ((1 : Op n) i) = FreeAlgebra.ι ℂ i := by
  simp [LatticeGap.row, Matrix.one_apply]

theorem polyAt_plus (a : ℝ) (U : Config n) (x : Site n) : LatticeGap.polyAt a U x plusRaw ∈ RealWord n := by
  refine plus_rows _ (a ^ (-(3 : ℝ) / 2)) x (fun a b => if b = a then 1 else 0) fun α c => ?_
  have : LatticeGap.factorAt U x (Letter.gluino [] α, c) = FreeAlgebra.ι ℂ (x, α, c) := row_one _
  simp only [LatticeGap.polyAt, FreeAlgebra.lift_ι_apply, this]
  simp [Letter.weight]

theorem magnetic_polyAt_plus (a : ℝ) (U : Config n) (y : Site (2 * n)) : Magnetic.polyAt a U y plusRaw ∈ RealWord n := by
  refine plus_rows _ (a ^ (-(3 : ℝ) / 2)) (Magnetic.fold y) (adjColor (Magnetic.twist y)) fun α c => ?_
  have : Magnetic.coverFactor (Magnetic.lift U) y (Letter.gluino [] α, c) = FreeAlgebra.ι ℂ (y, α, c) := row_one _
  simp only [Magnetic.polyAt, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, this, map_smul]
  simp [Letter.weight, Magnetic.down]

/-! ## The integrals -/

theorem integral_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {F : Ω → ℂ} (h : ∀ U, (F U).im = 0) : (∫ U, F U ∂μ).im = 0 := by
  have e : ∫ U, F U ∂μ = ((∫ U, (F U).re ∂μ : ℝ) : ℂ) := by
    refine (integral_congr_ae (.of_forall fun U => ?_)).trans (integral_ofReal (𝕜 := ℂ))
    exact Complex.ext rfl (h U)
  rw [e]; exact Complex.ofReal_im _

/-- The mean value in A. -/
theorem expect_real (β : ℝ) (O : Config n → Obs n) (h : ∀ U, O U ∈ RealWord n) : (LatticeGap.expect β 0 O).im = 0 := by
  have a : (∫ U, (XuGap.ActualFiniteSU2OverlapU01.gaugeDensity β U : ℂ) * berezin U 0 (O U) ∂linkMeasure n).im = 0 := by
    refine integral_real _ fun U => ?_
    by_cases hU : XuGap.ActualFiniteSU2OverlapU01.gaugeDensity β U = 0
    · simp [hU]
    · rw [Complex.im_ofReal_mul, berezin_eq, berezinOf_real (XuGap.ActualU2VacuumSign.actual_majorana_conj β U hU 0) (h U), mul_zero]
  have b : (denominator (n := n) β 0).im = 0 := by
    refine integral_real _ fun U => ?_
    by_cases hU : XuGap.ActualFiniteSU2OverlapU01.gaugeDensity β U = 0
    · simp [hU]
    · rw [Complex.im_ofReal_mul, XuGap.ActualU2VacuumSign.vacuum_im_zero β U hU 0, mul_zero]
  unfold LatticeGap.expect
  rw [Complex.div_im, a, b]; simp

theorem magnetic_integral_real (β : ℝ) (O : Config n → Obs n) (h : ∀ U, O U ∈ RealWord n) : (Magnetic.integral β 0 O).im = 0 := by
  refine integral_real _ fun U => ?_
  by_cases hU : Magnetic.gaugeDensity β U = 0
  · simp [hU]
  · rw [Complex.im_ofReal_mul, magnetic_eq, berezinOf_real (magnetic_conj hU 0) (h U), mul_zero]

theorem smear_real {ι : Type*} [Fintype ι] (Z a : ℝ) (f : ι → ℂ) (hf : ∀ y, (f y).im = 0) (O : ι → Obs n) (h : ∀ y, O y ∈ RealWord n) :
    (Z : ℂ) • ∑ y, (a ^ 4 : ℂ) • f y • O y ∈ RealWord n := by
  refine realWord_smul Z (sum_mem fun y _ => ?_)
  rw [← Complex.ofReal_pow, show f y = ((f y).re : ℂ) from Complex.ext rfl (hf y)]
  exact realWord_smul _ (realWord_smul _ (h y))

theorem aux_plus_real (X : Auxiliary P) (i N : ℕ) (f : Test) (hf : ∀ x, (f x).im = 0) (U : Config (X.size N)) :
    X.plus i N f U ∈ RealWord (X.size N) := by
  have h : (LatticeGap.expect (P.tr.β i N) 0 (plusSmear X i N f)).im = 0 :=
    expect_real _ _ fun U => smear_real _ _ _ (fun _ => hf _) _ fun x => polyAt_plus _ U x
  refine sub_mem (smear_real _ _ _ (fun _ => hf _) _ fun y => magnetic_polyAt_plus _ U y) ?_
  rw [Algebra.algebraMap_eq_smul_one, show LatticeGap.expect (P.tr.β i N) 0 (plusSmear X i N f) =
    ((LatticeGap.expect (P.tr.β i N) 0 (plusSmear X i N f)).re : ℂ) from Complex.ext rfl h]
  exact realWord_smul _ (one_mem _)

/-- The vacuum integral of P is real. -/
theorem vacuum_real (β : ℝ) : (Magnetic.vacuum n β 0).im = 0 := magnetic_integral_real β _ fun _ => one_mem _

/-- The undivided pair is real. -/
theorem pairInt_real (X : Auxiliary P) (i N : ℕ) : (pairInt X i N).im = 0 :=
  magnetic_integral_real _ _ fun U => mul_mem (aux_plus_real X i N X.f (fun x => (X.f_nonneg x).2) U)
    (aux_plus_real X i N X.g (fun x => (X.g_nonneg x).2) U)

end LatticeDag.Xi
#print axioms LatticeDag.Xi.vacuum_real
#print axioms LatticeDag.Xi.pairInt_real
