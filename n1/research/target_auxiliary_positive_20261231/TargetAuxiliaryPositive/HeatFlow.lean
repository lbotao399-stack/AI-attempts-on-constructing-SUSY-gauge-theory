import TargetReconstruction.Statements.AuxiliarySplit
import TargetAuxiliaryPositive.GrassmannDeriv
import TargetAuxiliaryPositive.CarExp
import TargetAuxiliaryPositive.SymmetriesSeam
import Paper.Symmetry

/-!
# Clause `(G1) HeatFlow` of `Statements/AuxiliarySplit.lean`

Proves `heatFlow_proved : TargetReconstruction.Step05.HeatFlow`.
-/

namespace TargetAuxiliaryPositive
open Matrix Complex Paper TargetReconstruction TargetReconstruction.Step05
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

section LeftDerivEq

variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- `TargetReconstruction.Step05.leftDeriv p` agrees with `grassDeriv p` on `Grass n`. -/
theorem leftDeriv_eq_grassDeriv (p : n) (x : Grass n) :
    leftDeriv p x = grassDeriv p x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    unfold leftDeriv
    rw [CliffordAlgebra.contractLeft_algebraMap, grassDeriv_algebraMap]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]
  | ι_mul y v hy =>
    change CliffordAlgebra.contractLeft (LinearMap.proj p) ((CliffordAlgebra.ι 0 v) * y) =
      grassDeriv p ((ExteriorAlgebra.ι ℂ v) * y)
    rw [CliffordAlgebra.contractLeft_ι_mul, grassDeriv_mul, grassParity_ι, grassDeriv_ι,
      Algebra.smul_def]
    change (algebraMap ℂ (Grass n) (v p)) * y - (ExteriorAlgebra.ι ℂ v) * leftDeriv p y =
      -(ExteriorAlgebra.ι ℂ v) * grassDeriv p y + (algebraMap ℂ (Grass n) (v p)) * y
    rw [hy]
    noncomm_ring

theorem form_transpose (M : Matrix n n ℂ) : Paper.form Mᵀ = -Paper.form M := by
  unfold Paper.form
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro q _
  rw [Matrix.transpose_apply, gen_anticomm q p, smul_neg]

theorem form_sub (A B : Matrix n n ℂ) : Paper.form (A - B) = Paper.form A - Paper.form B := by
  unfold Paper.form
  simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, smul_sub]

theorem form_smul_complex (c : ℂ) (M : Matrix n n ℂ) :
    Paper.form (c • M) = c • Paper.form M := by
  unfold Paper.form
  simp only [Matrix.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
  rw [smul_comm]

theorem form_eq_skew (M : Matrix n n ℂ) :
    Paper.form M = Paper.form ((1 / 2 : ℂ) • (M - Mᵀ)) := by
  rw [form_smul_complex, form_sub, form_transpose, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

/-- Action of `heat C W` on a Gaussian `gaussianOn A` when `Aᵀ = -A` and `(star W * C)ᵀ = -(star W * C)`. -/
theorem heat_gaussianOn (C W A : Matrix n n ℂ) (hA : Aᵀ = -A)
    (hWC : (star W * C)ᵀ = -(star W * C)) :
    heat C W (gaussianOn A) =
      Paper.form ((1 / 4 : ℂ) • (C * (W - star W))
        - (1 / 2 : ℂ) • (C * star W * C * A - (C * star W * C * A)ᵀ)
        + A * star W * C * A) * gaussianOn A
      + (-(1 / 2 : ℂ) * Matrix.trace (star W * C * A) - Matrix.trace W / 4) • gaussianOn A := by
  unfold heat
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, leftDeriv_eq_grassDeriv]
  -- Term 2: `∑ p q, (-(1/2) * (C * star W * C) p q) • (gen p * grassDeriv q (gaussianOn A))`
  have hT2 : (∑ p : n, ∑ q : n,
      (-(1 / 2 : ℂ) * (C * star W * C) p q) • (gen p * grassDeriv q (gaussianOn A))) =
      Paper.form (-(1 / 2 : ℂ) • (C * star W * C * A - (C * star W * C * A)ᵀ)) * gaussianOn A := by
    have h1 : (∑ p : n, ∑ q : n,
        (-(1 / 2 : ℂ) * (C * star W * C) p q) • (gen p * grassDeriv q (gaussianOn A))) =
        Paper.form (-(C * star W * C * A)) * gaussianOn A := by
      simp_rw [grassDeriv_gaussianOn A hA, ← mul_assoc, Finset.mul_sum, mul_smul_comm]
      unfold Paper.form
      rw [smul_mul_assoc, Finset.sum_mul]
      simp_rw [Finset.sum_mul, smul_mul_assoc]
      have hL : (∑ p : n, ∑ q : n,
          (-(1 / 2 : ℂ) * (C * star W * C) p q) •
            ∑ r : n, A q r • (gen p * gen r * gaussianOn A)) =
          ∑ p : n, ∑ r : n,
            ((1 / 2 : ℂ) * (-(C * star W * C * A)) p r) • (gen p * gen r * gaussianOn A) := by
        apply Finset.sum_congr rfl; intro p _
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        rw [← Finset.sum_smul]
        congr 1
        rw [Matrix.neg_apply, Matrix.mul_apply, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro q _
        ring
      rw [hL, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl; intro r _
      rw [smul_smul]
    rw [h1, form_eq_skew (-(C * star W * C * A))]
    congr 2
    ext p r
    simp [sub_eq_add_neg]; ring
  -- Term 3: `∑ p q, (-(1/2) * (star W * C) p q) • grassDeriv p (grassDeriv q (gaussianOn A))`
  have hdd : ∀ p q : n,
      grassDeriv p (grassDeriv q (gaussianOn A)) =
        A q p • gaussianOn A +
          (∑ r : n, ∑ s : n, (-(A q r * A p s)) • (gen r * gen s)) * gaussianOn A := by
    intro p q
    rw [grassDeriv_gaussianOn A hA, grassDeriv_mul, grassDeriv_gaussianOn A hA]
    have hpar : grassParity (∑ r : n, A q r • gen r) = -(∑ r : n, A q r • gen r) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro r _
      rw [map_smul, grassParity_gen, smul_neg]
    have hd1 : grassDeriv p (∑ r : n, A q r • gen r) = algebraMap ℂ (Grass n) (A q p) := by
      rw [map_sum, Finset.sum_eq_single p]
      · rw [map_smul, grassDeriv_gen, if_pos rfl, Algebra.algebraMap_eq_smul_one]
      · intro r _ hr; rw [map_smul, grassDeriv_gen, if_neg hr, smul_zero]
      · simp
    rw [hpar, hd1, ← Algebra.smul_def, add_comm]
    congr 1
    rw [← mul_assoc, neg_mul, Finset.sum_mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro r _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro s _
    rw [smul_mul_smul_comm, ← neg_smul]
  have hT3 : (∑ p : n, ∑ q : n,
      (-(1 / 2 : ℂ) * (star W * C) p q) • grassDeriv p (grassDeriv q (gaussianOn A))) =
      (-(1 / 2 : ℂ) * Matrix.trace (star W * C * A)) • gaussianOn A +
        Paper.form (A * star W * C * A) * gaussianOn A := by
    simp_rw [hdd, smul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      rw [Matrix.trace, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      ring
    · simp_rw [← smul_mul_assoc, ← Finset.sum_mul]
      congr 1
      unfold Paper.form
      simp_rw [Finset.smul_sum, smul_mul_assoc, smul_smul]
      have hswap : (∑ p : n, ∑ q : n, ∑ r : n, ∑ s : n,
          (-(1 / 2 : ℂ) * (star W * C) p q * -(A q r * A p s)) • (gen r * gen s)) =
          ∑ r : n, ∑ s : n, ∑ p : n, ∑ q : n,
          (-(1 / 2 : ℂ) * (star W * C) p q * -(A q r * A p s)) • (gen r * gen s) := by
        calc
          _ = ∑ p : n, ∑ r : n, ∑ q : n, ∑ s : n, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : n, ∑ p : n, ∑ q : n, ∑ s : n, _ := Finset.sum_comm
          _ = ∑ r : n, ∑ p : n, ∑ s : n, ∑ q : n, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : n, ∑ s : n, ∑ p : n, ∑ q : n, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _
      simp_rw [← Finset.sum_smul]
      congr 1
      have hmul_entry : (A * star W * C * A) r s =
          ∑ p : n, ∑ q : n, A r q * (star W * C) q p * A p s := by
        let M : Matrix n n ℂ := star W * C
        have h1 : A * star W * C * A = A * (M * A) := by simp only [M, Matrix.mul_assoc]
        rw [h1, Matrix.mul_apply]
        have h2 : ∀ q : n, A r q * (M * A) q s = ∑ p : n, A r q * M q p * A p s := by
          intro q
          rw [Matrix.mul_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _; ring
        simp_rw [h2]
        exact Finset.sum_comm
      rw [hmul_entry, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      have hAqr : A q r = -A r q := by
        have := congrFun (congrFun hA r) q
        simpa using this
      have hWCpq : (star W * C) p q = -(star W * C) q p := by
        have := congrFun (congrFun hWC q) p
        simpa using this
      rw [hAqr, hWCpq]
      ring
  rw [hT2, hT3]
  have hneg : Paper.form (-(1 / 2 : ℂ) • (C * star W * C * A - (C * star W * C * A)ᵀ)) =
      -Paper.form ((1 / 2 : ℂ) • (C * star W * C * A - (C * star W * C * A)ᵀ)) := by
    rw [form_smul_complex, form_smul_complex, neg_smul]
  rw [hneg, form_add, form_sub, add_mul, sub_mul, neg_mul, sub_smul]
  abel

end LeftDerivEq

section MatrixIdentities

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma intertwine_cfc_transpose (H K : Matrix n n ℂ) (hH : star H = H)
    (hHK : Hᵀ * K = K * H) (f : ℝ → ℝ) :
    (cfc f H)ᵀ * K = K * cfc f H := by
  have hH_sa : IsSelfAdjoint H := hH
  obtain ⟨p, hp⟩ := cfc_is_polynomial H hH_sa f
  rw [hp, transpose_aeval]
  exact intertwine_aeval hHK p

private lemma heat_matrix_identities (C Γ H : Matrix n n ℂ)
    (hC2 : C * C = -1) (hCt : Cᵀ = -C) (hCconj : C.map star = C)
    (hΓ2 : Γ * Γ = 1) (hH : star H = H)
    (hCGH : (C * (Γ * H))ᵀ = -(C * (Γ * H)))
    (hΓ : star Γ = Γ) (hCΓ : (C * Γ)ᵀ = -(C * Γ)) (u : ℝ) :
    let W := Γ * H
    let T := cfc (fun h : ℝ => Real.tanh (u * h / 2)) H
    let A := C * ((1 / 2 : ℝ) • (1 + Γ * T))
    Aᵀ = -A ∧
    (star W * C)ᵀ = -(star W * C) ∧
    (1 / 4 : ℂ) • (C * (W - star W))
      - (1 / 2 : ℂ) • (C * star W * C * A - (C * star W * C * A)ᵀ)
      + A * star W * C * A =
      (1 / 4 : ℂ) • (C * W * (1 - T * T)) ∧
    -(1 / 2 : ℂ) * Matrix.trace (star W * C * A) - Matrix.trace W / 4 =
      (1 / 4 : ℂ) * Matrix.trace (H * T) := by
  intro W T A
  have hH_herm : H.IsHermitian := hH
  have hΓtC : Γᵀ * C = C * Γ := by
    have h := hCΓ
    rw [transpose_mul, hCt, mul_neg] at h
    exact neg_inj.mp h
  have hWtC : Wᵀ * C = C * W := by
    have h := hCGH
    rw [transpose_mul, hCt, mul_neg] at h
    exact neg_inj.mp h
  have hHtCΓ : Hᵀ * (C * Γ) = (C * Γ) * H := by
    have h := hWtC
    change (Γ * H)ᵀ * C = C * (Γ * H) at h
    rw [transpose_mul, Matrix.mul_assoc, hΓtC] at h
    simpa only [Matrix.mul_assoc] using h
  have hTtCΓ : Tᵀ * (C * Γ) = (C * Γ) * T :=
    intertwine_cfc_transpose H (C * Γ) hH hHtCΓ _
  have hA_skew : Aᵀ = -A := by
    have hA_exp : A = (1 / 2 : ℂ) • C + (1 / 2 : ℂ) • (C * Γ * T) := by
      dsimp only [A]
      rw [mul_smul_comm, mul_add, mul_one, Matrix.mul_assoc]
      ext p q; simp [Complex.real_smul]
    rw [hA_exp, transpose_add, transpose_smul, transpose_smul, hCt, transpose_mul, hCΓ,
      mul_neg, hTtCΓ]
    ext p q; simp; ring
  have hW_star : star W = H * Γ := by
    dsimp only [W]
    rw [star_mul, hH, hΓ]
  have hWC_skew : (star W * C)ᵀ = -(star W * C) := by
    have hmap : (Wᵀ * C).map star = (C * W).map star := congrArg (Matrix.map · star) hWtC
    have hmul_map : ∀ X Y : Matrix n n ℂ, (X * Y).map star = X.map star * Y.map star :=
      fun X Y => (starRingEnd ℂ).mapMatrix.map_mul X Y
    rw [hmul_map, hmul_map, hCconj] at hmap
    have hWst : Wᵀ.map star = star W := rfl
    rw [hWst] at hmap
    rw [transpose_mul, hCt]
    have hst_tr : (star W)ᵀ = W.map star := by
      ext p q; simp [Matrix.star_apply]
    rw [hst_tr, neg_mul, ← hmap]
  have hCWC_tr : (C * star W * C)ᵀ = -star W := by
    rw [Matrix.mul_assoc, transpose_mul, hWC_skew, hCt, neg_mul_neg, Matrix.mul_assoc, hC2,
      mul_neg, mul_one]
  have hTH : T * H = H * T := by
    dsimp only [T]
    have h1 := cfc_mul_hermitian H hH_herm (fun h : ℝ => Real.tanh (u * h / 2)) (fun h : ℝ => h)
    have h2 := cfc_mul_hermitian H hH_herm (fun h : ℝ => h) (fun h : ℝ => Real.tanh (u * h / 2))
    rw [cfc_id_hermitian H hH_herm] at h1 h2
    rw [h1, h2]
    congr 1; funext h; ring
  have hA_c : A = (1 / 2 : ℂ) • (C * (1 + Γ * T)) := by
    dsimp only [A]
    rw [mul_smul_comm]
    ext p q; simp [Complex.real_smul]
  have hCWC_A : C * star W * C * A = -(1 / 2 : ℂ) • (C * H * Γ + C * H * T) := by
    rw [hA_c, mul_smul_comm]
    have h1 : C * star W * C * (C * (1 + Γ * T)) = -(C * H * Γ + C * H * T) := by
      calc
        C * star W * C * (C * (1 + Γ * T))
            = C * star W * (C * C) * (1 + Γ * T) := by simp only [Matrix.mul_assoc]
        _ = -(C * (H * Γ) * (1 + Γ * T)) := by rw [hC2, hW_star]; simp
        _ = -(C * H * Γ + C * H * (Γ * Γ) * T) := by
              rw [mul_add, mul_one]; simp only [Matrix.mul_assoc]
        _ = -(C * H * Γ + C * H * T) := by rw [hΓ2, mul_one]
    rw [h1, smul_neg, neg_smul]
  have hCWC_A_tr : (C * star W * C * A)ᵀ = (1 / 2 : ℂ) • (C * H * Γ + C * Γ * H * T * Γ) := by
    rw [transpose_mul, hA_skew, hCWC_tr, neg_mul_neg, hA_c, smul_mul_assoc, hW_star]
    congr 1
    calc
      C * (1 + Γ * T) * (H * Γ)
          = C * (H * Γ) + C * (Γ * (T * H) * Γ) := by
            rw [mul_add, mul_one, add_mul]; simp only [Matrix.mul_assoc]
      _ = C * H * Γ + C * Γ * H * T * Γ := by rw [hTH]; simp only [Matrix.mul_assoc]
  have hAWCA : A * star W * C * A =
      -(1 / 4 : ℂ) • (C * H * Γ + C * H * T + C * Γ * H * T * Γ + C * Γ * H * (T * T)) := by
    rw [hA_c]
    have h1 : ((1 / 2 : ℂ) • (C * (1 + Γ * T))) * star W * C * ((1 / 2 : ℂ) • (C * (1 + Γ * T))) =
        ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • (C * (1 + Γ * T) * star W * (C * C) * (1 + Γ * T)) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
    rw [h1, hC2, hW_star]
    have hnum : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
    rw [hnum]
    have h2 : C * (1 + Γ * T) * (H * Γ) * (-1) * (1 + Γ * T) =
        -(C * H * Γ + C * H * T + C * Γ * H * T * Γ + C * Γ * H * (T * T)) := by
      have h3 : (1 + Γ * T) * (H * Γ) * (1 + Γ * T) =
          H * Γ + H * T + Γ * H * T * Γ + Γ * H * (T * T) := by
        calc
          (1 + Γ * T) * (H * Γ) * (1 + Γ * T)
              = (H * Γ + Γ * (T * H) * Γ) * (1 + Γ * T) := by
                rw [add_mul, one_mul]; simp only [Matrix.mul_assoc]
          _ = (H * Γ + Γ * H * T * Γ) * (1 + Γ * T) := by rw [hTH]; simp only [Matrix.mul_assoc]
          _ = H * Γ + H * (Γ * Γ) * T + Γ * H * T * Γ + Γ * H * T * (Γ * Γ) * T := by
                rw [mul_add, mul_one, add_mul]; simp only [Matrix.mul_assoc]; abel
          _ = H * Γ + H * T + Γ * H * T * Γ + Γ * H * (T * T) := by
                rw [hΓ2, mul_one, mul_one]; simp only [Matrix.mul_assoc]
      calc
        C * (1 + Γ * T) * (H * Γ) * (-1) * (1 + Γ * T)
            = -(C * ((1 + Γ * T) * (H * Γ) * (1 + Γ * T))) := by
              simp only [mul_neg, neg_mul, mul_one, Matrix.mul_assoc]
        _ = -(C * (H * Γ + H * T + Γ * H * T * Γ + Γ * H * (T * T))) := by rw [h3]
        _ = -(C * H * Γ + C * H * T + C * Γ * H * T * Γ + C * Γ * H * (T * T)) := by
              simp only [mul_add, Matrix.mul_assoc]
    rw [h2, smul_neg, neg_smul]
  refine ⟨hA_skew, hWC_skew, ?_, ?_⟩
  · rw [hCWC_A_tr, hCWC_A, hAWCA, hW_star]
    dsimp only [W]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hm : (C * (Γ * H - H * Γ)) p q = (C * Γ * H) p q - (C * H * Γ) p q := by
      rw [mul_sub, Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_assoc]
    have hm2 : (C * (Γ * H) * (1 - T * T)) p q = (C * Γ * H) p q - (C * Γ * H * (T * T)) p q := by
      rw [mul_sub, mul_one, Matrix.sub_apply, ← Matrix.mul_assoc C Γ H]
    rw [hm, hm2]
    ring
  · have hWCA : star W * C * A = -(1 / 2 : ℂ) • (H * Γ + H * T) := by
      rw [hA_c, mul_smul_comm]
      have h1 : star W * C * (C * (1 + Γ * T)) = -(H * Γ + H * T) := by
        calc
          star W * C * (C * (1 + Γ * T))
              = star W * (C * C) * (1 + Γ * T) := by simp only [Matrix.mul_assoc]
          _ = -(H * Γ * (1 + Γ * T)) := by rw [hC2, hW_star]; simp
          _ = -(H * Γ + H * (Γ * Γ) * T) := by rw [mul_add, mul_one]; simp only [Matrix.mul_assoc]
          _ = -(H * Γ + H * T) := by rw [hΓ2, mul_one]
      rw [h1, smul_neg, neg_smul]
    rw [hWCA, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm H Γ]
    change -(1 / 2 : ℂ) * (-(1 / 2 : ℂ) * (Matrix.trace W + Matrix.trace (H * T))) -
      Matrix.trace W / 4 = (1 / 4 : ℂ) * Matrix.trace (H * T)
    ring

end MatrixIdentities

section GrassmannCalculus

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Weak derivative of a curve `F : ℝ → Grass n` tested against all `ℂ`-linear functionals. -/
def HasGrassDeriv (F : ℝ → Grass n) (F' : Grass n) (u : ℝ) : Prop :=
  ∀ φ : Grass n →ₗ[ℂ] ℂ, HasDerivAt (fun t => φ (F t)) (φ F') u

omit [Fintype n] [DecidableEq n] in
private lemma hasGrassDeriv_const (x : Grass n) (u : ℝ) :
    HasGrassDeriv (fun _ => x) 0 u := fun φ => by
  simpa using hasDerivAt_const u (φ x)

omit [Fintype n] [DecidableEq n] in
private lemma hasGrassDeriv_add {F G : ℝ → Grass n} {F' G' : Grass n} {u : ℝ}
    (hF : HasGrassDeriv F F' u) (hG : HasGrassDeriv G G' u) :
    HasGrassDeriv (fun t => F t + G t) (F' + G') u := fun φ => by
  simp only [map_add]
  exact (hF φ).add (hG φ)

omit [Fintype n] [DecidableEq n] in
private lemma hasGrassDeriv_smul_const {c : ℂ} {F : ℝ → Grass n} {F' : Grass n} {u : ℝ}
    (hF : HasGrassDeriv F F' u) :
    HasGrassDeriv (fun t => c • F t) (c • F') u := fun φ => by
  simp only [map_smul, smul_eq_mul]
  exact (hF φ).const_mul c

omit [Fintype n] [DecidableEq n] in
private lemma hasGrassDeriv_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → Grass n) (F' : ι → Grass n) (u : ℝ)
    (h : ∀ i ∈ s, HasGrassDeriv (F i) (F' i) u) :
    HasGrassDeriv (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, F' i) u := fun φ => by
  simp only [map_sum]
  exact HasDerivAt.fun_sum fun i hi => h i hi φ

omit [Fintype n] [DecidableEq n] in
private lemma hasGrassDeriv_smul {c : ℝ → ℂ} {c' : ℂ} {F : ℝ → Grass n} {F' : Grass n} {u : ℝ}
    (hc : HasDerivAt c c' u) (hF : HasGrassDeriv F F' u) :
    HasGrassDeriv (fun t => c t • F t) (c' • F u + c u • F') u := fun φ => by
  simp only [map_add, map_smul, smul_eq_mul]
  exact hc.mul (hF φ)

private lemma hasGrassDeriv_mul_form {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ}
    {G : ℝ → Grass n} {G' : Grass n} {u : ℝ}
    (hA : ∀ p q, HasDerivAt (fun t => A t p q) (A' p q) u)
    (hG : HasGrassDeriv G G' u) :
    HasGrassDeriv (fun t => Paper.form (A t) * G t)
      (Paper.form A' * G u + Paper.form (A u) * G') u := by
  intro φ
  have hexp : ∀ t, φ (Paper.form (A t) * G t) =
      (1 / 2 : ℂ) * ∑ p : n, ∑ q : n, A t p q * φ (gen p * gen q * G t) := by
    intro t
    unfold Paper.form
    rw [smul_mul_assoc, map_smul, smul_eq_mul, Finset.sum_mul, map_sum]
    congr 1
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl; intro q _
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
  have hrhs : φ (Paper.form A' * G u + Paper.form (A u) * G') =
      (1 / 2 : ℂ) * ∑ p : n, ∑ q : n,
        (A' p q * φ (gen p * gen q * G u) + A u p q * φ (gen p * gen q * G')) := by
    rw [map_add]
    have h1 : φ (Paper.form A' * G u) =
        (1 / 2 : ℂ) * ∑ p : n, ∑ q : n, A' p q * φ (gen p * gen q * G u) := by
      unfold Paper.form
      rw [smul_mul_assoc, map_smul, smul_eq_mul, Finset.sum_mul, map_sum]
      congr 1
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [smul_mul_assoc, map_smul, smul_eq_mul]
    have h2 : φ (Paper.form (A u) * G') =
        (1 / 2 : ℂ) * ∑ p : n, ∑ q : n, A u p q * φ (gen p * gen q * G') := by
      unfold Paper.form
      rw [smul_mul_assoc, map_smul, smul_eq_mul, Finset.sum_mul, map_sum]
      congr 1
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [smul_mul_assoc, map_smul, smul_eq_mul]
    rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro p _
    rw [← Finset.sum_add_distrib]
  simp_rw [hexp]
  rw [hrhs]
  refine HasDerivAt.const_mul (1 / 2 : ℂ) ?_
  refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ?_
  exact (hA p q).mul (hG (φ.comp (LinearMap.mulLeft ℂ (gen p * gen q))))

private lemma hasGrassDeriv_gaussianOn {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {u : ℝ}
    (hA : ∀ p q, HasDerivAt (fun t => A t p q) (A' p q) u) :
    HasGrassDeriv (fun t => gaussianOn (A t)) (Paper.form A' * gaussianOn (A u)) u := by
  have hpow : ∀ k : ℕ,
      HasGrassDeriv (fun t => Paper.form (A t) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) • (Paper.form A' * Paper.form (A u) ^ k)) u := by
    intro k
    induction k with
    | zero =>
      have h := hasGrassDeriv_mul_form hA (hasGrassDeriv_const (1 : Grass n) u)
      intro φ
      simpa using h φ
    | succ k ih =>
      have h := hasGrassDeriv_mul_form hA ih
      intro φ
      have hφ := h φ
      refine (hφ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        dsimp only; rw [pow_succ'])).congr_deriv ?_
      congr 1
      have hcomm : Paper.form (A u) * Paper.form A' = Paper.form A' * Paper.form (A u) :=
        form_comm (A u) (Paper.form A')
      calc
        Paper.form A' * Paper.form (A u) ^ (k + 1) +
            Paper.form (A u) * (((k + 1 : ℕ) : ℂ) • (Paper.form A' * Paper.form (A u) ^ k))
            = Paper.form A' * Paper.form (A u) ^ (k + 1) +
                ((k + 1 : ℕ) : ℂ) • (Paper.form A' * (Paper.form (A u) * Paper.form (A u) ^ k)) := by
              rw [mul_smul_comm, ← mul_assoc, hcomm, mul_assoc]
        _ = ((1 : ℂ) + ((k + 1 : ℕ) : ℂ)) • (Paper.form A' * Paper.form (A u) ^ (k + 1)) := by
              rw [← pow_succ', add_smul, one_smul]
        _ = ((k + 1 + 1 : ℕ) : ℂ) • (Paper.form A' * Paper.form (A u) ^ (k + 1)) := by
              congr 1; push_cast; ring
  have hsum := hasGrassDeriv_sum (Finset.range (Fintype.card n + 1))
    (fun k t => (k.factorial : ℂ)⁻¹ • Paper.form (A t) ^ k)
    (fun k => match k with
      | 0 => 0
      | k + 1 => (k.factorial : ℂ)⁻¹ • (Paper.form A' * Paper.form (A u) ^ k))
    u (fun k _ => by
      cases k with
      | zero =>
        simpa using hasGrassDeriv_const (1 : Grass n) u
      | succ k =>
        have h := hasGrassDeriv_smul_const (c := ((k + 1).factorial : ℂ)⁻¹) (hpow k)
        intro φ
        refine (h φ).congr_deriv ?_
        congr 1
        rw [smul_smul]
        congr 1
        have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
          exact_mod_cast Nat.factorial_succ k
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [hfac, mul_inv, mul_comm ((k + 1 : ℕ) : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hk1, mul_one])
  intro φ
  refine (hsum φ).congr_deriv ?_
  congr 1
  rw [Finset.sum_range_succ', add_zero]
  unfold gaussianOn
  rw [Finset.mul_sum, Finset.sum_range_succ]
  have hlast : Paper.form A' *
      (((Fintype.card n).factorial : ℂ)⁻¹ • Paper.form (A u) ^ Fintype.card n) = 0 := by
    by_cases h0 : Fintype.card n = 0
    · haveI : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
      simp [Paper.form]
    · rw [form_pow_eq_zero (A u) (by omega), smul_zero, mul_zero]
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl; intro k _
  rw [mul_smul_comm]

private lemma hasDerivAt_cfc_tanh (H : Matrix n n ℂ) (hH : H.IsHermitian) (u : ℝ) (p q : n) :
    HasDerivAt (fun t : ℝ => cfc (fun h : ℝ => Real.tanh (t * h / 2)) H p q)
      (((1 / 2 : ℂ) • (H * (1 - cfc (fun h : ℝ => Real.tanh (u * h / 2)) H *
        cfc (fun h : ℝ => Real.tanh (u * h / 2)) H))) p q) u := by
  let V : Matrix n n ℂ := hH.eigenvectorUnitary
  have hunfold : ∀ f : ℝ → ℝ,
      cfc f H p q = ∑ i : n, (V p i * (star V) i q) * (f (hH.eigenvalues i) : ℂ) := by
    intro f
    rw [hH.cfc_eq]
    change (V * diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * star V) p q = _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.mul_diagonal]
    ring
  have hrhs_cfc : (1 / 2 : ℂ) • (H * (1 - cfc (fun h : ℝ => Real.tanh (u * h / 2)) H *
      cfc (fun h : ℝ => Real.tanh (u * h / 2)) H)) =
      cfc (fun h : ℝ => h / 2 * (1 - Real.tanh (u * h / 2) ^ 2)) H := by
    rw [cfc_mul_hermitian H hH, ← cfc_one_hermitian H hH, cfc_sub_hermitian H hH]
    conv_lhs => arg 2; arg 1; rw [← cfc_id_hermitian H hH]
    rw [cfc_mul_hermitian H hH]
    have hsm : (1 / 2 : ℂ) • cfc (fun h : ℝ => h * (1 - Real.tanh (u * h / 2) * Real.tanh (u * h / 2))) H =
        (1 / 2 : ℝ) • cfc (fun h : ℝ => h * (1 - Real.tanh (u * h / 2) * Real.tanh (u * h / 2))) H := by
      ext r s; simp [Complex.real_smul]
    rw [hsm, cfc_smul_hermitian H hH]
    congr 1; funext h; ring
  rw [hrhs_cfc, hunfold]
  simp_rw [hunfold]
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine HasDerivAt.const_mul (V p i * (star V) i q) ?_
  have hreal : HasDerivAt (fun t : ℝ => Real.tanh (t * hH.eigenvalues i / 2))
      (hH.eigenvalues i / 2 * (1 - Real.tanh (u * hH.eigenvalues i / 2) ^ 2)) u := by
    have hlin : HasDerivAt (fun t : ℝ => t * hH.eigenvalues i / 2) (hH.eigenvalues i / 2) u := by
      simpa [one_mul] using ((hasDerivAt_id u).mul_const (hH.eigenvalues i)).div_const 2
    have ht : HasDerivAt (fun x : ℝ => Real.tanh x)
        (1 - Real.tanh (u * hH.eigenvalues i / 2) ^ 2) (u * hH.eigenvalues i / 2) := by
      have hdiv : (fun x : ℝ => Real.tanh x) = fun x => Real.sinh x / Real.cosh x :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [hdiv]
      have hd := (Real.hasDerivAt_sinh (u * hH.eigenvalues i / 2)).div
        (Real.hasDerivAt_cosh (u * hH.eigenvalues i / 2)) (Real.cosh_pos _).ne'
      refine hd.congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]
      have hch : Real.cosh (u * hH.eigenvalues i / 2) ≠ 0 := (Real.cosh_pos _).ne'
      field_simp [hch]
    have hcomp := ht.comp u hlin
    refine hcomp.congr_deriv ?_; ring
  exact hreal.ofReal_comp

/-- **(G1) `HeatFlow`**: `heatState C Γ H` solves `Φ' = heat C (Γ * H) Φ`. -/
theorem heatFlow_proved : HeatFlow := by
  intro n _ _ C Γ H hC2 hCt hCconj hΓ2 hH hCGH hΓ hCΓ φ u
  have hH_herm : H.IsHermitian := hH
  let T : ℝ → Matrix n n ℂ := fun t => cfc (fun h : ℝ => Real.tanh (t * h / 2)) H
  let A : ℝ → Matrix n n ℂ := fun t => C * ((1 / 2 : ℝ) • (1 + Γ * T t))
  let w : ℝ → ℂ := fun t =>
    ((Real.exp ((Matrix.trace (cfc (fun h : ℝ => Real.log (Real.cosh (t * h / 2))) H)).re / 2) : ℝ) : ℂ)
  obtain ⟨hA_skew, hWC_skew, hquad, hscal⟩ :=
    heat_matrix_identities C Γ H hC2 hCt hCconj hΓ2 hH hCGH hΓ hCΓ u
  have hA_deriv : ∀ p q : n, HasDerivAt (fun t => A t p q)
      (((1 / 4 : ℂ) • (C * (Γ * H) * (1 - T u * T u))) p q) u := by
    intro p q
    have hA_eq : ∀ t : ℝ, A t p q =
        (1 / 2 : ℂ) * C p q + (1 / 2 : ℂ) * ∑ r : n, (C * Γ) p r * T t r q := by
      intro t
      dsimp only [A]
      rw [mul_smul_comm, mul_add, mul_one, ← Matrix.mul_assoc]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Complex.real_smul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    simp_rw [hA_eq]
    have hsum := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) =>
      (hasDerivAt_cfc_tanh H hH_herm u r q).const_mul ((C * Γ) p r)
    have htot := (hasDerivAt_const u ((1 / 2 : ℂ) * C p q)).add (hsum.const_mul (1 / 2 : ℂ))
    refine htot.congr_deriv ?_
    rw [zero_add]
    have hmul : ((1 / 4 : ℂ) • (C * (Γ * H) * (1 - T u * T u))) p q =
        (1 / 2 : ℂ) * ∑ r : n, (C * Γ) p r *
          (((1 / 2 : ℂ) • (H * (1 - T u * T u))) r q) := by
      have h1 : (1 / 4 : ℂ) • (C * (Γ * H) * (1 - T u * T u)) =
          (1 / 2 : ℂ) • ((C * Γ) * ((1 / 2 : ℂ) • (H * (1 - T u * T u)))) := by
        rw [mul_smul_comm, smul_smul]
        congr 1
        · norm_num
        · simp only [Matrix.mul_assoc]
      rw [h1, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    rw [hmul]
  have hG_deriv : HasGrassDeriv (fun t => gaussianOn (A t))
      (Paper.form ((1 / 4 : ℂ) • (C * (Γ * H) * (1 - T u * T u))) * gaussianOn (A u)) u :=
    hasGrassDeriv_gaussianOn hA_deriv
  have hw_deriv : HasDerivAt w
      (((1 / 4 : ℂ) * Matrix.trace (H * T u)) * w u) u := by
    have hlog := hasDerivAt_trace_log_cosh H hH_herm u
    have hexp := hlog.exp.ofReal_comp
    refine hexp.congr_deriv ?_
    have htr_real : ((Matrix.trace (H * T u)).re : ℂ) = Matrix.trace (H * T u) := by
      have hmul : H * T u = cfc (fun h : ℝ => h * Real.tanh (u * h / 2)) H := by
        dsimp only [T]
        conv_lhs => arg 1; rw [← cfc_id_hermitian H hH_herm]
        exact cfc_mul_hermitian H hH_herm (fun h => h) (fun h => Real.tanh (u * h / 2))
      rw [hmul, trace_cfc_hermitian H hH_herm, ← Complex.ofReal_sum, Complex.ofReal_re]
    dsimp only [w]
    push_cast
    rw [htr_real]
    ring
  have hstate := hasGrassDeriv_smul hw_deriv hG_deriv φ
  refine hstate.congr_deriv ?_
  congr 1
  change ((((1 / 4 : ℂ) * Matrix.trace (H * T u)) * w u) • gaussianOn (A u) +
      w u • (Paper.form ((1 / 4 : ℂ) • (C * (Γ * H) * (1 - T u * T u))) * gaussianOn (A u))) =
    heat C (Γ * H) (w u • gaussianOn (A u))
  rw [map_smul, heat_gaussianOn C (Γ * H) (A u) hA_skew hWC_skew, hquad, hscal]
  rw [smul_add, smul_smul, add_comm]
  congr 1
  rw [mul_comm]

end GrassmannCalculus

end
end TargetAuxiliaryPositive
