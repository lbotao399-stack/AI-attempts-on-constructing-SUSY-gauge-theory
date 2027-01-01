import TargetReconstruction.Statements.AuxiliarySplit
import TargetAuxiliaryPositive.GrassmannDeriv
import TargetAuxiliaryPositive.SeamRetiming

/-!
# Clauses `(L1) Symmetries` and `(L2) SeamMove` of `Statements/AuxiliarySplit.lean`

Proves:
- `gaussianOn_add`: `gaussianOn (A + B) = gaussianOn A * gaussianOn B`.
- `symmetries_proved : TargetReconstruction.Step05.Symmetries` (L1).
- `seamMove_proved : TargetReconstruction.Step05.SeamMove` (L2).
-/

namespace TargetAuxiliaryPositive
open Matrix Complex Paper TargetReconstruction TargetReconstruction.Step05
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

section GaussianAdd

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem form_add (A B : Matrix n n ℂ) : Paper.form (A + B) = Paper.form A + Paper.form B := by
  unfold Paper.form
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

theorem gaussianOn_mul (A B : Matrix n n ℂ) :
    gaussianOn A * gaussianOn B = gaussianOn (A + B) := by
  have hcomm : Commute (Paper.form A) (Paper.form B) := form_comm A (Paper.form B)
  let N := Fintype.card n
  have hnilA : ∀ k, N < k → Paper.form A ^ k = 0 := fun k hk => form_pow_eq_zero A (by omega)
  have hnilB : ∀ k, N < k → Paper.form B ^ k = 0 := fun k hk => form_pow_eq_zero B (by omega)
  have hnilAB : ∀ k, N < k → Paper.form (A + B) ^ k = 0 := fun k hk => form_pow_eq_zero (A + B) (by omega)
  let term : ℕ × ℕ → Grass n := fun ij =>
    ((ij.1.factorial : ℂ)⁻¹ • Paper.form A ^ ij.1) * ((ij.2.factorial : ℂ)⁻¹ • Paper.form B ^ ij.2)
  have hterm_zero : ∀ ij : ℕ × ℕ, ¬ (ij.1 < N + 1 ∧ ij.2 < N + 1) → term ij = 0 := by
    intro ⟨a, b⟩ h
    unfold term
    by_cases ha : a < N + 1
    · have hb : N < b := by omega
      rw [hnilB b hb, smul_zero, mul_zero]
    · have ha' : N < a := by omega
      rw [hnilA a ha', smul_zero, zero_mul]
  let diag : ℕ → Finset (ℕ × ℕ) := fun k => (Finset.range (k + 1)).image (fun i => (i, k - i))
  have hprod_eq :
      (∑ i ∈ Finset.range (N + 1), (i.factorial : ℂ)⁻¹ • Paper.form A ^ i) *
        (∑ j ∈ Finset.range (N + 1), (j.factorial : ℂ)⁻¹ • Paper.form B ^ j) =
      ∑ k ∈ Finset.range (2 * N + 1), ∑ i ∈ Finset.range (k + 1), term (i, k - i) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hsub : Finset.range (N + 1) ×ˢ Finset.range (N + 1) ⊆
        (Finset.range (2 * N + 1)).biUnion diag := by
      intro ⟨a, b⟩ hab
      simp only [Finset.mem_product, Finset.mem_range] at hab
      simp only [Finset.mem_biUnion, Finset.mem_range, diag, Finset.mem_image]
      refine ⟨a + b, by omega, a, by omega, ?_⟩
      ext <;> simp
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_image]
        intro a _ b _ h; exact congrArg Prod.fst h
      · intro k₁ _ k₂ _ hne
        show Disjoint (diag k₁) (diag k₂)
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [diag, Finset.mem_image, Finset.mem_range] at h1 h2
        obtain ⟨i₁, hi₁, he₁⟩ := h1
        obtain ⟨i₂, hi₂, he₂⟩ := h2
        have h1' : a = i₁ ∧ b = k₁ - i₁ := Prod.mk.inj he₁.symm
        have h2' : a = i₂ ∧ b = k₂ - i₂ := Prod.mk.inj he₂.symm
        exact hne (by omega)
    · intro ij _ hij
      apply hterm_zero
      simpa [Finset.mem_product, Finset.mem_range] using hij
  have hbin : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), term (i, k - i) =
      (k.factorial : ℂ)⁻¹ • Paper.form (A + B) ^ k := by
    intro k
    rw [form_add, hcomm.add_pow, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    unfold term
    rw [smul_mul_smul_comm]
    have hcast : Paper.form A ^ i * Paper.form B ^ (k - i) * (k.choose i : Grass n) =
        (k.choose i : ℂ) • (Paper.form A ^ i * Paper.form B ^ (k - i)) := by
      rw [Algebra.smul_def, Algebra.commutes, map_natCast]
    rw [hcast, smul_smul]
    congr 1
    have hchoose : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
        (k.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfki : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    calc
      (i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹
          = (k.factorial : ℂ)⁻¹ * ((k.factorial : ℂ) *
              ((i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hfk, one_mul]
      _ = (k.factorial : ℂ)⁻¹ * (k.choose i : ℂ) := by
            rw [← hchoose]
            field_simp [hfi, hfki]
  change (∑ i ∈ Finset.range (N + 1), (i.factorial : ℂ)⁻¹ • Paper.form A ^ i) *
      (∑ j ∈ Finset.range (N + 1), (j.factorial : ℂ)⁻¹ • Paper.form B ^ j) =
      ∑ k ∈ Finset.range (N + 1), (k.factorial : ℂ)⁻¹ • Paper.form (A + B) ^ k
  rw [hprod_eq]
  simp_rw [hbin]
  refine (Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ 2 * N + 1)) ?_).symm
  intro k _ hk
  have hgt : N < k := by simp only [Finset.mem_range] at hk; omega
  rw [hnilAB k hgt, smul_zero]

end GaussianAdd

section SymmetriesAndSeamMove

variable {N : ℕ+}

theorem rowSign_eq_seamSignMat : rowSign N = seamSignMat (N.val / 2) := rfl

/-- **(L1) `Symmetries`**: Hermiticity of `hermitianWilson (seam N) U` and skew-symmetry
of `C * (γ₅ * movedWilson U)`. -/
theorem symmetries_proved : Symmetries := by
  intro N U
  have hH_sa : star (hermitianWilson (seam N) U) = hermitianWilson (seam N) U := by
    rw [← hermitian_is]
    exact (YM.CF.Lat.frame adjointHom U (seam N)).selfadjoint
  refine ⟨hH_sa, ?_⟩
  have hR_sq : rowSign N * rowSign N = 1 := seamSignMat_sq (N.val / 2)
  have hR_tr : (rowSign N)ᵀ = rowSign N := seamSignMat_transpose (N.val / 2)
  have hR_five : rowSign N * onSpin gammaFive = onSpin gammaFive * rowSign N :=
    seamSignMat_comm_onSpin (N.val / 2) gammaFive
  have hR_charge : rowSign N * onSpin chargeConj = onSpin chargeConj * rowSign N :=
    seamSignMat_comm_onSpin (N.val / 2) chargeConj
  have hfive_sq : onSpin (N := N) gammaFive * onSpin gammaFive = 1 := by
    rw [spin_mul, five_sq, spin_one]
  have hC_tr : (onSpin (N := N) chargeConj)ᵀ = -onSpin chargeConj := by
    rw [spin_transpose, charge_skew, spin_neg]
  have hW : onSpin chargeConj * (onSpin gammaFive * movedWilson U) =
      rowSign N * (onSpin chargeConj * wilson (seam N) U) * rowSign N := by
    unfold movedWilson hermitianWilson
    calc
      onSpin chargeConj * (onSpin gammaFive * (rowSign N * (onSpin gammaFive * wilson (seam N) U) * rowSign N))
          = onSpin chargeConj * (((onSpin gammaFive * rowSign N) * onSpin gammaFive) * wilson (seam N) U * rowSign N) := by
            simp only [Matrix.mul_assoc]
      _ = onSpin chargeConj * ((rowSign N * (onSpin gammaFive * onSpin gammaFive)) * wilson (seam N) U * rowSign N) := by
            rw [← hR_five]; simp only [Matrix.mul_assoc]
      _ = (onSpin chargeConj * rowSign N) * wilson (seam N) U * rowSign N := by
            rw [hfive_sq, mul_one]; simp only [Matrix.mul_assoc]
      _ = rowSign N * (onSpin chargeConj * wilson (seam N) U) * rowSign N := by
            rw [← hR_charge]; simp only [Matrix.mul_assoc]
  rw [hW]
  rw [transpose_mul, transpose_mul, transpose_mul, hR_tr, hC_tr]
  calc
    rowSign N * ((wilson (seam N) U)ᵀ * -onSpin chargeConj * rowSign N)
        = -(rowSign N * ((wilson (seam N) U)ᵀ * onSpin chargeConj) * rowSign N) := by
          simp only [mul_neg, neg_mul, Matrix.mul_assoc]
    _ = -(rowSign N * (onSpin chargeConj * wilson (seam N) U) * rowSign N) := by
          rw [wilson_transpose]

private lemma rowSign_conj_cfc (U : GaugeField N) {f : ℝ → ℝ} (hf : Continuous f) :
    rowSign N * cfc f (hermitianWilson (seam N) U) * rowSign N =
      cfc f (movedWilson U) := by
  let uS : unitary (FieldOp N) := ⟨rowSign N, by
    rw [Unitary.mem_iff]
    exact ⟨by rw [rowSign_eq_seamSignMat, seamSignMat_star, seamSignMat_sq],
           by rw [rowSign_eq_seamSignMat, seamSignMat_star, seamSignMat_sq]⟩⟩
  let e : FieldOp N ≃⋆ₐ[ℂ] FieldOp N := Unitary.conjStarAlgAut ℂ (FieldOp N) uS
  have he : ∀ M : FieldOp N, e M = rowSign N * M * rowSign N := by
    intro M
    change (uS : FieldOp N) * M * star (uS : FieldOp N) = _
    simp [uS, rowSign_eq_seamSignMat, seamSignMat_star]
  have hcont : Continuous e := by
    have : (e : FieldOp N → FieldOp N) = fun M => rowSign N * M * rowSign N := funext he
    rw [this]; fun_prop
  have hsa : IsSelfAdjoint (hermitianWilson (seam N) U) := (symmetries_proved N U).1
  have hsa' : IsSelfAdjoint (e (hermitianWilson (seam N) U)) := by
    change star (e (hermitianWilson (seam N) U)) = e (hermitianWilson (seam N) U)
    rw [← map_star, hsa]
  have hmap : e (cfc f (hermitianWilson (seam N) U)) = cfc f (e (hermitianWilson (seam N) U)) :=
    StarAlgHomClass.map_cfc e f (hermitianWilson (seam N) U)
      (hf := hf.continuousOn) (hφ := hcont) (ha := hsa) (hφa := hsa')
  simpa only [he, movedWilson] using hmap

/-- **(L2) `SeamMove`**: conjugating by `rowSign N` moves the seam into the reflection plane
and separates the mass factor `gaussian (m • onSpin chargeConj)` from `heatState`. -/
theorem seamMove_proved : SeamMove := by
  intro N u m U θ hN hθ x hx y hy
  obtain ⟨P, hP2⟩ := hN
  have hN2P : N.val = 2 * P := by omega
  have hPpos : 0 < P := by have := N.pos; omega
  have hPdiv : N.val / 2 = P := by omega
  have hR_eq : rowSign N = seamSignMat P := by rw [rowSign_eq_seamSignMat, hPdiv]
  have hcont_tanh : Continuous fun h : ℝ => Real.tanh (u * h / 2) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (by fun_prop)).div
      (Real.continuous_cosh.comp (by fun_prop)) fun _ => (Real.cosh_pos _).ne'
  have hcont_log : Continuous fun h : ℝ => Real.log (Real.cosh (u * h / 2)) :=
    (Real.continuous_cosh.comp (by fun_prop)).log fun _ => (Real.cosh_pos _).ne'
  have hweight : auxWeight u U =
      Real.exp ((trace (cfc (fun h : ℝ => Real.log (Real.cosh (u * h / 2)))
        (movedWilson U))).re / 2) := by
    unfold auxWeight
    congr 3
    rw [← rowSign_conj_cfc U hcont_log, Matrix.trace_mul_cycle,
      rowSign_eq_seamSignMat, seamSignMat_sq, one_mul]
  have hR_sq : rowSign N * rowSign N = 1 := seamSignMat_sq (N.val / 2)
  have hR_five : rowSign N * onSpin gammaFive = onSpin gammaFive * rowSign N :=
    seamSignMat_comm_onSpin (N.val / 2) gammaFive
  have hR_charge : rowSign N * onSpin chargeConj = onSpin chargeConj * rowSign N :=
    seamSignMat_comm_onSpin (N.val / 2) chargeConj
  have hconj_mat : (rowSign N)ᵀ * (onSpin chargeConj * auxOperator u m U) * rowSign N =
      m • onSpin chargeConj +
      onSpin chargeConj * ((1 / 2 : ℝ) •
        (1 + onSpin gammaFive * cfc (fun h : ℝ => Real.tanh (u * h / 2)) (movedWilson U))) := by
    rw [rowSign_eq_seamSignMat, seamSignMat_transpose, ← rowSign_eq_seamSignMat]
    have hconj_aux : rowSign N * auxOperator u m U * rowSign N =
        (m : ℂ) • (1 : FieldOp N) +
        (1 / 2 : ℝ) • (1 + onSpin gammaFive *
          cfc (fun h : ℝ => Real.tanh (u * h / 2)) (movedWilson U)) := by
      unfold auxOperator
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hR_sq]
      congr 3
      calc
        rowSign N * (onSpin gammaFive *
            cfc (fun h : ℝ => Real.tanh (u * h / 2)) (hermitianWilson (seam N) U)) * rowSign N
            = (rowSign N * onSpin gammaFive) *
                cfc (fun h : ℝ => Real.tanh (u * h / 2)) (hermitianWilson (seam N) U) * rowSign N := by
              simp only [Matrix.mul_assoc]
        _ = onSpin gammaFive * (rowSign N *
                cfc (fun h : ℝ => Real.tanh (u * h / 2)) (hermitianWilson (seam N) U) * rowSign N) := by
              rw [hR_five]; simp only [Matrix.mul_assoc]
        _ = onSpin gammaFive *
              cfc (fun h : ℝ => Real.tanh (u * h / 2)) (movedWilson U) := by
              rw [rowSign_conj_cfc U hcont_tanh]
    calc
      rowSign N * (onSpin chargeConj * auxOperator u m U) * rowSign N
          = (rowSign N * onSpin chargeConj) * auxOperator u m U * rowSign N := by
            simp only [Matrix.mul_assoc]
      _ = onSpin chargeConj * (rowSign N * auxOperator u m U * rowSign N) := by
            rw [hR_charge]; simp only [Matrix.mul_assoc]
      _ = onSpin chargeConj * ((m : ℂ) • (1 : FieldOp N) +
            (1 / 2 : ℝ) • (1 + onSpin gammaFive *
              cfc (fun h : ℝ => Real.tanh (u * h / 2)) (movedWilson U))) := by
            rw [hconj_aux]
      _ = m • onSpin chargeConj +
            onSpin chargeConj * ((1 / 2 : ℝ) • (1 + onSpin gammaFive *
              cfc (fun h : ℝ => Real.tanh (u * h / 2)) (movedWilson U))) := by
            rw [mul_add, mul_smul_comm, mul_one]
            have hm : (m : ℂ) • onSpin (N := N) chargeConj = m • onSpin chargeConj := by
              ext p q; simp [Complex.real_smul]
            rw [hm]
  have hy_fix : subst (rowSign N) y = y := by
    rw [hR_eq]
    apply subst_seamSignMat_of_adjoin P
    exact Algebra.adjoin_mono (by
      rintro g ⟨z, α, a, hz, rfl⟩
      exact ⟨z, α, a, (valMinAbs_neg_site_props P hPpos hN2P z hz).2.1, rfl⟩) hy
  have hx_fix : subst (rowSign N) (θ x) = θ x := by
    rw [hR_eq]
    apply subst_seamSignMat_of_adjoin P
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro g ⟨z, α, a, hz, rfl⟩
      rw [hθ.gluino]
      refine Subalgebra.sum_mem _ fun β _ => Subalgebra.smul_mem _ ?_ _
      exact Algebra.subset_adjoin ⟨mirrorGluinoSite z, β, a,
        (valMinAbs_neg_site_props P hPpos hN2P z hz).2.2, rfl⟩
    · intro r
      rw [Algebra.algebraMap_eq_smul_one, hθ.smul, hθ.one]
      exact Subalgebra.smul_mem _ (one_mem _) _
    · intro a b _ _ ha hb
      rw [hθ.add]
      exact add_mem ha hb
    · intro a b _ _ ha hb
      rw [hθ.mul]
      exact mul_mem hb ha
  have hber := berezin_subst (rowSign N)
    (gaussian (onSpin chargeConj * auxOperator u m U) * (θ x * y))
  rw [rowSign_eq_seamSignMat, seamSignMat_det (N.val / 2), one_mul, ← rowSign_eq_seamSignMat] at hber
  change berezin (subst (rowSign N)
    (gaussianOn (onSpin chargeConj * auxOperator u m U) * (θ x * y))) =
    berezin (gaussian (onSpin chargeConj * auxOperator u m U) * (θ x * y)) at hber
  rw [map_mul (subst (rowSign N)), map_mul (subst (rowSign N)), hx_fix, hy_fix, gaussian_subst,
    hconj_mat, ← gaussianOn_mul] at hber
  rw [← hber, hweight]
  unfold heatState
  simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  rfl

end SymmetriesAndSeamMove

end
end TargetAuxiliaryPositive
