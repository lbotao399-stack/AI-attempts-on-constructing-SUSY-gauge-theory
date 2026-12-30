import LatticeGap.Fields

/-!
# The matrix test of #1525 for the exterior square

`w(B) = tr(B)³ - det(B) tr(B⁻¹)³` is zero for `B = ∧²S` (`wickDefect_wedge`), and `-135/8` and `-57375/512` for the two
diagonal matrices which the running coupling gives (`wickDefect_values`). `det B = λ³` is needed
(`wickDefect_reflection`).
-/

noncomputable section

open scoped BigOperators
open Matrix

namespace LatticeGap

/-- The six pairs `i < j` of spin components. -/
def spinPair : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

theorem spinPair_0 : spinPair 0 = (0, 1) := rfl
theorem spinPair_1 : spinPair 1 = (0, 2) := rfl
theorem spinPair_2 : spinPair 2 = (0, 3) := rfl
theorem spinPair_3 : spinPair 3 = (1, 2) := rfl
theorem spinPair_4 : spinPair 4 = (1, 3) := rfl
theorem spinPair_5 : spinPair 5 = (2, 3) := rfl

/-- The exterior square of a spin matrix. -/
def wedge (S : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 6) (Fin 6) ℂ := fun p q =>
  S (spinPair p).1 (spinPair q).1 * S (spinPair p).2 (spinPair q).2 -
    S (spinPair p).1 (spinPair q).2 * S (spinPair p).2 (spinPair q).1

/-- `w(B) = tr(B)³ - det(B) tr(B⁻¹)³`. -/
def wickDefect (B : Matrix (Fin 6) (Fin 6) ℂ) : ℂ := B.trace ^ 3 - B.det * B⁻¹.trace ^ 3

theorem wedge_mul (S R : Matrix (Fin 4) (Fin 4) ℂ) : wedge (S * R) = wedge S * wedge R := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  simp only [wedge, Matrix.mul_apply, Fin.sum_univ_four]
  generalize (spinPair p).1 = a, (spinPair p).2 = b, (spinPair q).1 = c, (spinPair q).2 = d
  simp only [spinPair_0, spinPair_1, spinPair_2, spinPair_3, spinPair_4, spinPair_5]
  ring

theorem wedge_one : wedge 1 = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [wedge, spinPair, Matrix.one_apply]

/-- The volume pairing of two-forms. -/
def volPair : Matrix (Fin 6) (Fin 6) ℂ := fun p q =>
  if q = ![5, 4, 3, 2, 1, 0] p then ![1, -1, 1, 1, -1, 1] p else 0

theorem volPair_apply (p q : Fin 6) : volPair p q =
    if q = ![5, 4, 3, 2, 1, 0] p then ![1, -1, 1, 1, -1, 1] p else 0 := rfl

theorem mul_volPair (A : Matrix (Fin 6) (Fin 6) ℂ) (p q : Fin 6) :
    (A * volPair) p q = ![1, -1, 1, 1, -1, 1] q * A p (![5, 4, 3, 2, 1, 0] q) := by
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  simp only [volPair_apply]
  fin_cases q <;> simp

theorem volPair_sq : volPair * volPair = 1 := by
  ext p q
  rw [mul_volPair, volPair_apply]
  fin_cases p <;> fin_cases q <;> simp

theorem det_four (S : Matrix (Fin 4) (Fin 4) ℂ) : S.det =
    wedge S 0 0 * wedge S 5 5 - wedge S 0 1 * wedge S 5 4 + wedge S 0 2 * wedge S 5 3 +
      wedge S 0 3 * wedge S 5 2 - wedge S 0 4 * wedge S 5 1 + wedge S 0 5 * wedge S 5 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, wedge, spinPair_0, spinPair_1,
    spinPair_2, spinPair_3, spinPair_4, spinPair_5]
  simp [Fin.succAbove, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

set_option maxHeartbeats 2000000 in
/-- `Bᵀ G B = (det S) G` for `B = ∧² S`. -/
theorem wedge_pairing (S : Matrix (Fin 4) (Fin 4) ℂ) :
    (wedge S)ᵀ * volPair * wedge S = S.det • volPair := by
  have h : ∀ p q, ((wedge S)ᵀ * volPair * wedge S) p q =
      wedge S 0 p * wedge S 5 q - wedge S 1 p * wedge S 4 q + wedge S 2 p * wedge S 3 q +
        wedge S 3 p * wedge S 2 q - wedge S 4 p * wedge S 1 q + wedge S 5 p * wedge S 0 q := by
    intro p q
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    simp only [mul_volPair, Matrix.transpose_apply]
    simp
    ring
  ext p q
  rw [h, Matrix.smul_apply, smul_eq_mul, volPair_apply]
  have d := det_four S
  generalize S.det = δ at d ⊢
  simp only [wedge, spinPair_0, spinPair_1, spinPair_2, spinPair_3, spinPair_4, spinPair_5] at d ⊢
  fin_cases p
  all_goals fin_cases q
  all_goals simp [spinPair]
  all_goals first | (rw [d]; ring) | ring

theorem volPair_det : volPair.det ≠ 0 := by
  intro h
  have := congrArg Matrix.det volPair_sq
  simp [h] at this

theorem wedge_det_sq (S : Matrix (Fin 4) (Fin 4) ℂ) : (wedge S).det ^ 2 = S.det ^ 6 := by
  have h : (wedge S).det * volPair.det * (wedge S).det = S.det ^ 6 * volPair.det := by
    calc _ = ((wedge S)ᵀ * volPair * wedge S).det := by
          rw [Matrix.det_mul _ (wedge S), Matrix.det_mul (wedge S)ᵀ, det_transpose]
      _ = (S.det • volPair).det := by rw [wedge_pairing]
      _ = _ := by rw [Matrix.det_smul, Fintype.card_fin]
  apply mul_right_cancel₀ volPair_det
  rw [sq, ← h]
  exact mul_right_comm _ _ _

/-- `det (∧² S) = (det S)³`. -/
theorem wedge_det (S : Matrix (Fin 4) (Fin 4) ℂ) : (wedge S).det = S.det ^ 3 := by
  have key : ∀ R : Matrix (Fin 4) (Fin 4) ℂ, (wedge (R * R)).det = (R * R).det ^ 3 := by
    intro R
    rw [wedge_mul, det_mul, det_mul]
    have := wedge_det_sq R
    generalize (wedge R).det = a, R.det = b at this ⊢
    linear_combination this
  refine Matrix.diagonal_transvection_induction (fun S => (wedge S).det = S.det ^ 3) S ?_ ?_ ?_
  · intro d _
    choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (d i) (n := 2) (by norm_num)
    have : Matrix.diagonal d = Matrix.diagonal r * Matrix.diagonal r := by
      rw [diagonal_mul_diagonal]
      exact congrArg _ (funext fun i => by rw [← hr i, sq])
    rw [this]; exact key _
  · intro t
    have : t.toMatrix = Matrix.transvection t.i t.j (t.c / 2) * Matrix.transvection t.i t.j (t.c / 2) := by
      rw [Matrix.transvection_mul_transvection_same (h := t.hij), add_halves]; rfl
    rw [this]; exact key _
  · intro A B hA hB
    rw [wedge_mul, det_mul, det_mul, hA, hB, mul_pow]

/-- What the witness needs: `Bᵀ G B = λ G` with `G` invertible gives `tr B = λ tr B⁻¹`; together
with `det B = λ³` this gives `w(B) = 0`. -/
theorem wickDefect_conformal (B G : Matrix (Fin 6) (Fin 6) ℂ) (lam : ℂ) (hB : B.det ≠ 0)
    (hG : G.det ≠ 0) (h : Bᵀ * G * B = lam • G) (hd : B.det = lam ^ 3) : wickDefect B = 0 := by
  have hb := isUnit_iff_ne_zero.mpr hB
  have hg := isUnit_iff_ne_zero.mpr hG
  have e : Bᵀ = lam • (G * B⁻¹ * G⁻¹) := by
    calc Bᵀ = Bᵀ * G * B * B⁻¹ * G⁻¹ := by
          rw [Matrix.mul_assoc (Bᵀ * G), mul_nonsing_inv _ hb, Matrix.mul_one, Matrix.mul_assoc,
            mul_nonsing_inv _ hg, Matrix.mul_one]
      _ = _ := by rw [h, Matrix.smul_mul, Matrix.smul_mul]
  have t : B.trace = lam * B⁻¹.trace := by
    rw [← trace_transpose B, e, trace_smul, trace_mul_comm, ← Matrix.mul_assoc,
      nonsing_inv_mul _ hg, Matrix.one_mul, smul_eq_mul]
  rw [wickDefect, t, hd]; ring

/-- The condition on the determinant is needed: the pairing alone leaves a sign. -/
theorem wickDefect_reflection : ∃ B : Matrix (Fin 6) (Fin 6) ℂ,
    Bᵀ * volPair * B = (1 : ℂ) • volPair ∧ B.det = -1 ∧ wickDefect B ≠ 0 := by
  let B : Matrix (Fin 6) (Fin 6) ℂ := (Equiv.swap (0 : Fin 6) 5).permMatrix ℂ
  have hb : ∀ p q, B p q = if Equiv.swap (0 : Fin 6) 5 p = q then 1 else 0 := fun p q => by
    simp [B, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
  have hB : B * B = 1 := by
    ext p q
    rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap (0 : Fin 6) 5 p)]
    · rw [hb, hb, Matrix.one_apply]; simp
    · intro k _ hk
      rw [hb p k, if_neg (Ne.symm hk), zero_mul]
    · simp
  have hi : B⁻¹ = B := inv_eq_left_inv hB
  have hd : B.det = -1 := by
    rw [Matrix.det_permutation, Equiv.Perm.sign_swap (by decide)]; simp
  have ht : B.trace = 4 := by
    simp only [Matrix.trace, Matrix.diag, hb, Fin.sum_univ_six]
    simp [Equiv.swap_apply_def]; norm_num
  refine ⟨B, ?_, hd, ?_⟩
  · ext p q
    have e : ((Bᵀ * volPair) * B) p q = (Bᵀ * volPair) p (Equiv.swap (0 : Fin 6) 5 q) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap (0 : Fin 6) 5 q)]
      · rw [hb]; simp
      · intro k _ hk
        rw [hb, if_neg, mul_zero]
        rintro rfl; simp at hk
      · simp
    rw [e, mul_volPair, Matrix.transpose_apply, hb, one_smul, volPair_apply]
    revert p q
    intro p q
    fin_cases p <;> fin_cases q <;> simp [Equiv.swap_apply_def]
  · rw [wickDefect, hi, hd, ht]; norm_num

theorem wickDefect_wedge (S : Matrix (Fin 4) (Fin 4) ℂ) (h : (wedge S).det ≠ 0) :
    wickDefect (wedge S) = 0 :=
  wickDefect_conformal _ volPair S.det h volPair_det (wedge_pairing S) (wedge_det S)

/-- `diag(b,b,1,1,1,1)`. -/
def twoFour (b : ℂ) : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal ![b, b, 1, 1, 1, 1]

theorem twoFour_mul (a b : ℂ) : twoFour a * twoFour b = twoFour (a * b) := by
  rw [twoFour, twoFour, diagonal_mul_diagonal, twoFour]
  exact congrArg _ (funext fun i => by fin_cases i <;> simp)

theorem twoFour_one : twoFour 1 = 1 := by
  rw [twoFour, ← diagonal_one]
  exact congrArg _ (funext fun i => by fin_cases i <;> simp)

theorem twoFour_inv {b : ℂ} (hb : b ≠ 0) : (twoFour b)⁻¹ = twoFour b⁻¹ :=
  inv_eq_right_inv (by rw [twoFour_mul, mul_inv_cancel₀ hb, twoFour_one])

theorem twoFour_det (b : ℂ) : (twoFour b).det = b ^ 2 := by
  simp [twoFour, det_diagonal, Fin.prod_univ_succ, sq]

theorem wickDefect_twoFour {b : ℂ} (hb : b ≠ 0) :
    wickDefect (twoFour b) = 8 * (b - 1) ^ 3 * (b + 1) / b := by
  rw [wickDefect, twoFour_inv hb, twoFour_det]
  simp only [twoFour, trace_diagonal, Fin.sum_univ_succ]
  simp
  field_simp
  ring

/-- With `A = diag(1/2,1/2,1,1,1,1)`: `w(A²) = -135/8` and `w(A⁴) = -57375/512`. -/
theorem wickDefect_values :
    wickDefect (twoFour (1 / 2) ^ 2) = -135 / 8 ∧ wickDefect (twoFour (1 / 2) ^ 4) = -57375 / 512 := by
  have e2 : twoFour (1 / 2) ^ 2 = twoFour (1 / 4) := by rw [sq, twoFour_mul]; norm_num
  have e4 : twoFour (1 / 2) ^ 4 = twoFour (1 / 16) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, e2, sq, twoFour_mul]; norm_num
  rw [e2, e4, wickDefect_twoFour (by norm_num), wickDefect_twoFour (by norm_num)]
  norm_num

theorem wickDefect_smul (c : ℂ) (hc : c ≠ 0) (B : Matrix (Fin 6) (Fin 6) ℂ) (hB : B.det ≠ 0) :
    wickDefect (c • B) = c ^ 3 * wickDefect B := by
  have hi : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
    apply inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB)]
  rw [wickDefect, wickDefect, hi, trace_smul, trace_smul, det_smul, Fintype.card_fin]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem wickDefect_conj (Z B : Matrix (Fin 6) (Fin 6) ℂ) (hZ : Z.det ≠ 0) :
    wickDefect (Z * B * Z⁻¹) = wickDefect B := by
  have hz := isUnit_iff_ne_zero.mpr hZ
  have ht : ∀ C : Matrix (Fin 6) (Fin 6) ℂ, (Z * C * Z⁻¹).trace = C.trace := by
    intro C
    rw [trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul _ hz, Matrix.one_mul]
  have hi : (Z * B * Z⁻¹)⁻¹ = Z * B⁻¹ * Z⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hz, ← Matrix.mul_assoc]
  have hd : (Z * B * Z⁻¹).det = B.det := by
    have : Z.det * Z⁻¹.det = 1 := by rw [← det_mul, mul_nonsing_inv _ hz, det_one]
    rw [det_mul, det_mul]; linear_combination B.det * this
  rw [wickDefect, wickDefect, hi, hd, ht, ht]

theorem wedge_inv (S : Matrix (Fin 4) (Fin 4) ℂ) (h : (wedge S).det ≠ 0) :
    (wedge S)⁻¹ = wedge S⁻¹ := by
  have hS : S.det ≠ 0 := by
    intro h0; rw [wedge_det, h0] at h; simp at h
  exact inv_eq_right_inv (by
    rw [← wedge_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS), wedge_one])

/-- Four positions `x₁, x₂, y₁, y₂`: all changes of basis cancel in the cycle. -/
theorem wickDefect_cycle (X₁ X₂ Y₁ Y₂ : Matrix (Fin 6) (Fin 6) ℂ)
    (S₁₁ S₁₂ S₂₁ S₂₂ : Matrix (Fin 4) (Fin 4) ℂ) (c : ℂ)
    (h₁₁ : (c • (X₁ * wedge S₁₁ * Y₁ᵀ)).det ≠ 0) (h₁₂ : (c • (X₁ * wedge S₁₂ * Y₂ᵀ)).det ≠ 0)
    (h₂₁ : (c • (X₂ * wedge S₂₁ * Y₁ᵀ)).det ≠ 0) (h₂₂ : (c • (X₂ * wedge S₂₂ * Y₂ᵀ)).det ≠ 0) :
    wickDefect ((c • (X₁ * wedge S₁₁ * Y₁ᵀ)) * (c • (X₂ * wedge S₂₁ * Y₁ᵀ))⁻¹ *
      (c • (X₂ * wedge S₂₂ * Y₂ᵀ)) * (c • (X₁ * wedge S₁₂ * Y₂ᵀ))⁻¹) = 0 := by
  simp only [det_smul, det_mul, Fintype.card_fin, mul_ne_zero_iff] at h₁₁ h₁₂ h₂₁ h₂₂
  obtain ⟨hc, ⟨hX₁, hS₁₁⟩, hY₁⟩ := h₁₁
  obtain ⟨-, ⟨-, hS₁₂⟩, hY₂⟩ := h₁₂
  obtain ⟨-, ⟨hX₂, hS₂₁⟩, -⟩ := h₂₁
  obtain ⟨-, ⟨-, hS₂₂⟩, -⟩ := h₂₂
  have hc : c ≠ 0 := by rintro rfl; simp at hc
  have inv : ∀ (X w Y : Matrix (Fin 6) (Fin 6) ℂ), X.det ≠ 0 → w.det ≠ 0 → Y.det ≠ 0 →
      (c • (X * w * Y))⁻¹ = c⁻¹ • (Y⁻¹ * w⁻¹ * X⁻¹) := by
    intro X w Y hX hw hY
    apply inv_eq_right_inv
    have a := mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX)
    have b := mul_nonsing_inv w (isUnit_iff_ne_zero.mpr hw)
    have d := mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hY)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    calc X * w * Y * (Y⁻¹ * w⁻¹ * X⁻¹) = X * (w * (Y * Y⁻¹) * w⁻¹) * X⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [d, Matrix.mul_one, b, Matrix.mul_one, a]
  rw [inv _ _ _ hX₂ hS₂₁ hY₁, inv _ _ _ hX₁ hS₁₂ hY₂]
  have a := mul_nonsing_inv Y₁ᵀ (isUnit_iff_ne_zero.mpr hY₁)
  have b := nonsing_inv_mul X₂ (isUnit_iff_ne_zero.mpr hX₂)
  have d := mul_nonsing_inv Y₂ᵀ (isUnit_iff_ne_zero.mpr hY₂)
  have e : (c • (X₁ * wedge S₁₁ * Y₁ᵀ)) * (c⁻¹ • (Y₁ᵀ⁻¹ * (wedge S₂₁)⁻¹ * X₂⁻¹)) *
      (c • (X₂ * wedge S₂₂ * Y₂ᵀ)) * (c⁻¹ • (Y₂ᵀ⁻¹ * (wedge S₁₂)⁻¹ * X₁⁻¹)) =
      X₁ * wedge (S₁₁ * S₂₁⁻¹ * S₂₂ * S₁₂⁻¹) * X₁⁻¹ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show c⁻¹ * (c * (c⁻¹ * c)) = 1 by field_simp, one_smul, wedge_mul, wedge_mul, wedge_mul,
      ← wedge_inv _ hS₂₁, ← wedge_inv _ hS₁₂]
    calc _ = X₁ * wedge S₁₁ * (Y₁ᵀ * Y₁ᵀ⁻¹) * (wedge S₂₁)⁻¹ * (X₂⁻¹ * X₂) * wedge S₂₂ *
          (Y₂ᵀ * Y₂ᵀ⁻¹) * (wedge S₁₂)⁻¹ * X₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [a, b, d]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [e, wickDefect_conj _ _ hX₁]
  apply wickDefect_wedge
  rw [wedge_mul, wedge_mul, wedge_mul, ← wedge_inv _ hS₂₁, ← wedge_inv _ hS₁₂]
  simp only [det_mul, mul_ne_zero_iff]
  have u : ∀ B : Matrix (Fin 6) (Fin 6) ℂ, B.det ≠ 0 → B⁻¹.det ≠ 0 := fun B hB => by
    rw [det_nonsing_inv]; simpa using hB
  exact ⟨⟨⟨hS₁₁, u _ hS₂₁⟩, hS₂₂⟩, u _ hS₁₂⟩

end LatticeGap

#print axioms LatticeGap.wickDefect_values
#print axioms LatticeGap.wickDefect_wedge
