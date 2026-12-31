import NativeCAR432
import NativeFlow432
import Filled432
import Paper.Symmetry
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# CAR conjugation by `exponential (t • quantize F H)` and `cfc` hyperbolic identities

Proves:
1. For any `Filled F occ` in `Carrier Q` and any matrix `H : Mat Q`:
   - `exponential (t • quantize F H) * F.creation q * exponential ((-t) • quantize F H) = ∑ p, (NormedSpace.exp (t • H)) p q • F.creation p`
   - `exponential (t • quantize F H) * F.removal p * exponential ((-t) • quantize F H) = ∑ q, (NormedSpace.exp ((-t) • H)) p q • F.removal q`
2. For any Hermitian matrix `H : Mat Q`:
   - `NormedSpace.exp (t • H) = cfc (fun h : ℝ => Real.exp (t * h)) H`
   - Hyperbolic `cfc` identities (`cosh`, `sinh`, `tanh`, `(1 + exp(uH))`, and `d/du (trace (log cosh (uH/2))).re / 2`).
-/

namespace TargetAuxiliaryPositive
open Matrix Complex TwistedVacuum
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

section CarConjugation

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem car_comm_creation {F : Fermions Q (Carrier Q)} {occ : Q → Bool}
    (hF : Filled F occ) (H : Mat Q) (q : Q) :
    quantize F H * F.creation q - F.creation q * quantize F H =
      ∑ p : Q, H p q • F.creation p := by
  have hcc : ∀ i j : Q, F.creation i * F.creation j = -(F.creation j * F.creation i) := by
    intro i j
    have h := hF.car (true, i) (true, j)
    simp only [letter, contraction, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hrc : ∀ j : Q, F.removal j * F.creation q + F.creation q * F.removal j =
      (if j = q then (1 : ℂ) else 0) • (1 : Carrier Q) := by
    intro j
    have h := hF.car (false, j) (true, q)
    simpa [letter, contraction] using h
  unfold quantize
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Q, H p j • (F.creation p * F.removal j) * F.creation q -
      F.creation q * (H p j • (F.creation p * F.removal j)) =
      if j = q then H p q • F.creation p else 0 := by
    intro j
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have hsub : F.creation p * F.removal j * F.creation q -
        F.creation q * (F.creation p * F.removal j) =
        F.creation p * (F.removal j * F.creation q + F.creation q * F.removal j) := by
      calc
        F.creation p * F.removal j * F.creation q - F.creation q * (F.creation p * F.removal j)
            = F.creation p * (F.removal j * F.creation q) -
                (F.creation q * F.creation p) * F.removal j := by simp only [mul_assoc]
        _ = F.creation p * (F.removal j * F.creation q) -
              (-(F.creation p * F.creation q)) * F.removal j := by rw [hcc q p]
        _ = F.creation p * (F.removal j * F.creation q + F.creation q * F.removal j) := by
              noncomm_ring
    rw [hsub, hrc j]
    by_cases hj : j = q
    · subst hj; simp
    · simp [hj]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem car_comm_removal {F : Fermions Q (Carrier Q)} {occ : Q → Bool}
    (hF : Filled F occ) (H : Mat Q) (p : Q) :
    quantize F H * F.removal p - F.removal p * quantize F H =
      -∑ q : Q, H p q • F.removal q := by
  have hrr : ∀ i j : Q, F.removal i * F.removal j = -(F.removal j * F.removal i) := by
    intro i j
    have h := hF.car (false, i) (false, j)
    simp only [letter, contraction, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hcr : ∀ i : Q, F.creation i * F.removal p + F.removal p * F.creation i =
      (if i = p then (1 : ℂ) else 0) • (1 : Carrier Q) := by
    intro i
    have h := hF.car (true, i) (false, p)
    simpa [letter, contraction] using h
  unfold quantize
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  have hinner : ∀ i : Q,
      (∑ j : Q, H i j • (F.creation i * F.removal j)) * F.removal p -
      F.removal p * ∑ j : Q, H i j • (F.creation i * F.removal j) =
      if i = p then -∑ j : Q, H p j • F.removal j else 0 := by
    intro i
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Q, H i j • (F.creation i * F.removal j) * F.removal p -
        F.removal p * (H i j • (F.creation i * F.removal j)) =
        -(if i = p then H p j • F.removal j else 0) := by
      intro j
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      have hsub : F.creation i * F.removal j * F.removal p -
          F.removal p * (F.creation i * F.removal j) =
          -(F.creation i * F.removal p + F.removal p * F.creation i) * F.removal j := by
        calc
          F.creation i * F.removal j * F.removal p - F.removal p * (F.creation i * F.removal j)
              = F.creation i * (F.removal j * F.removal p) -
                  (F.removal p * F.creation i) * F.removal j := by simp only [mul_assoc]
          _ = F.creation i * (-(F.removal p * F.removal j)) -
                (F.removal p * F.creation i) * F.removal j := by rw [hrr j p]
          _ = -(F.creation i * F.removal p + F.removal p * F.creation i) * F.removal j := by
                noncomm_ring
      rw [hsub, hcr i]
      by_cases hi : i = p
      · subst hi; simp
      · simp [hi]
    simp only [hterm]
    by_cases hi : i = p
    · subst hi; simp [Finset.sum_neg_distrib]
    · simp [hi]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib]

theorem exp_real_smul_mul_neg {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (X : A) (t : ℝ) :
    NormedSpace.exp (t • X) * NormedSpace.exp ((-t) • X) = 1 := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hc : Commute (t • X) ((-t) • X) := (Commute.refl X).smul_left t |>.smul_right (-t)
  rw [← NormedSpace.exp_add_of_commute hc, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

theorem exp_real_smul_neg_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (X : A) (t : ℝ) :
    NormedSpace.exp ((-t) • X) * NormedSpace.exp (t • X) = 1 := by
  simpa using exp_real_smul_mul_neg X (-t)

private lemma hasDerivAt_exp_neg_smul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (X : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • X)) (-(NormedSpace.exp ((-t) • X) * X)) t := by
  have h1 := hasDerivAt_exp_smul_const X (-t)
  have h2 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
  have h3 := HasDerivAt.scomp t h1 h2
  refine h3.congr_deriv ?_
  simp only [neg_smul, one_smul]

theorem exp_quantize_conj_creation {F : Fermions Q (Carrier Q)} {occ : Q → Bool}
    (hF : Filled F occ) (H : Mat Q) (t : ℝ) (q : Q) :
    exponential (t • quantize F H) * F.creation q * exponential ((-t) • quantize F H) =
      ∑ p : Q, (NormedSpace.exp (t • H)) p q • F.creation p := by
  let Qop : Carrier Q := quantize F H
  let M : ℝ → Carrier Q := fun s => ∑ p : Q, (NormedSpace.exp (s • H)) p q • F.creation p
  let g : ℝ → Carrier Q := fun s => NormedSpace.exp ((-s) • Qop) * M s * NormedSpace.exp (s • Qop)
  have hM_deriv : ∀ s : ℝ, HasDerivAt M
      (∑ p : Q, (H * NormedSpace.exp (s • H)) p q • F.creation p) s := by
    intro s
    have hE : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • H))
        (NormedSpace.exp (s • H) * H) s := hasDerivAt_exp_smul_const H s
    have hcH : NormedSpace.exp (s • H) * H = H * NormedSpace.exp (s • H) := by
      letI : NormedAlgebra ℚ (Mat Q) := NormedAlgebra.restrictScalars ℚ ℝ (Mat Q)
      exact ((Commute.refl H).smul_left s).exp_left.eq
    rw [hcH] at hE
    let lin : Mat Q →L[ℝ] Carrier Q :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A : Mat Q => ∑ p : Q, A p q • F.creation p
          map_add' := fun A B => by
            simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r A => by
            simp only [Matrix.smul_apply, RingHom.id_apply, Complex.real_smul, Finset.smul_sum]
            apply Finset.sum_congr rfl; intro p _
            rw [mul_smul, Complex.coe_smul] }
    exact lin.hasFDerivAt.comp_hasDerivAt s hE
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h1 := hasDerivAt_exp_neg_smul Qop s
    have h2 := hM_deriv s
    have h3 := hasDerivAt_exp_smul_const Qop s
    have hprod := (h1.mul h2).mul h3
    change HasDerivAt g _ s at hprod
    refine hprod.congr_deriv ?_
    simp only [Pi.mul_apply]
    have hcomm_M : Qop * M s - M s * Qop =
        ∑ p : Q, (H * NormedSpace.exp (s • H)) p q • F.creation p := by
      dsimp only [Qop, M]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      have h1' : (∑ r : Q, (quantize F H * ((NormedSpace.exp (s • H)) r q • F.creation r) -
          (NormedSpace.exp (s • H)) r q • F.creation r * quantize F H)) =
          ∑ r : Q, (NormedSpace.exp (s • H)) r q • ∑ p : Q, H p r • F.creation p := by
        apply Finset.sum_congr rfl; intro r _
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, car_comm_creation hF H r]
      rw [h1']
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      rw [Matrix.mul_apply, Finset.sum_smul]
      apply Finset.sum_congr rfl; intro r _
      rw [mul_comm]
    have hQcomm : NormedSpace.exp (s • Qop) * Qop = Qop * NormedSpace.exp (s • Qop) := by
      letI : NormedAlgebra ℚ (Carrier Q) := NormedAlgebra.restrictScalars ℚ ℝ (Carrier Q)
      exact ((Commute.refl Qop).smul_left s).exp_left.eq
    rw [hQcomm, ← hcomm_M]
    noncomm_ring
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) t 0
  have hg0 : g 0 = F.creation q := by
    simp only [g, M, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hg0] at hg_const
  unfold exponential
  calc
    NormedSpace.exp (t • Qop) * F.creation q * NormedSpace.exp ((-t) • Qop)
        = NormedSpace.exp (t • Qop) * g t * NormedSpace.exp ((-t) • Qop) := by rw [hg_const]
    _ = (NormedSpace.exp (t • Qop) * NormedSpace.exp ((-t) • Qop)) * M t *
          (NormedSpace.exp (t • Qop) * NormedSpace.exp ((-t) • Qop)) := by
          dsimp only [g]; simp only [mul_assoc]
    _ = M t := by rw [exp_real_smul_mul_neg Qop t, one_mul, mul_one]

theorem exp_quantize_conj_removal {F : Fermions Q (Carrier Q)} {occ : Q → Bool}
    (hF : Filled F occ) (H : Mat Q) (t : ℝ) (p : Q) :
    exponential (t • quantize F H) * F.removal p * exponential ((-t) • quantize F H) =
      ∑ q : Q, (NormedSpace.exp ((-t) • H)) p q • F.removal q := by
  let Qop : Carrier Q := quantize F H
  let M : ℝ → Carrier Q := fun s => ∑ q : Q, (NormedSpace.exp ((-s) • H)) p q • F.removal q
  let g : ℝ → Carrier Q := fun s => NormedSpace.exp ((-s) • Qop) * M s * NormedSpace.exp (s • Qop)
  have hM_deriv : ∀ s : ℝ, HasDerivAt M
      (-∑ q : Q, (NormedSpace.exp ((-s) • H) * H) p q • F.removal q) s := by
    intro s
    have hE := hasDerivAt_exp_neg_smul H s
    let lin : Mat Q →L[ℝ] Carrier Q :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A : Mat Q => ∑ q : Q, A p q • F.removal q
          map_add' := fun A B => by
            simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r A => by
            simp only [Matrix.smul_apply, RingHom.id_apply, Complex.real_smul, Finset.smul_sum]
            apply Finset.sum_congr rfl; intro p _
            rw [mul_smul, Complex.coe_smul] }
    have hcomp := lin.hasFDerivAt.comp_hasDerivAt s hE
    refine hcomp.congr_deriv ?_
    simp [lin, Finset.sum_neg_distrib]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h1 := hasDerivAt_exp_neg_smul Qop s
    have h2 := hM_deriv s
    have h3 := hasDerivAt_exp_smul_const Qop s
    have hprod := (h1.mul h2).mul h3
    change HasDerivAt g _ s at hprod
    refine hprod.congr_deriv ?_
    simp only [Pi.mul_apply]
    have hcomm_M : Qop * M s - M s * Qop =
        -∑ q : Q, (NormedSpace.exp ((-s) • H) * H) p q • F.removal q := by
      dsimp only [Qop, M]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      have h1' : (∑ r : Q, (quantize F H * ((NormedSpace.exp ((-s) • H)) p r • F.removal r) -
          (NormedSpace.exp ((-s) • H)) p r • F.removal r * quantize F H)) =
          -∑ r : Q, (NormedSpace.exp ((-s) • H)) p r • ∑ q : Q, H r q • F.removal q := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro r _
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, car_comm_removal hF H r, smul_neg]
      rw [h1']
      congr 1
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      rw [Matrix.mul_apply, Finset.sum_smul]
    have hQcomm : NormedSpace.exp (s • Qop) * Qop = Qop * NormedSpace.exp (s • Qop) := by
      letI : NormedAlgebra ℚ (Carrier Q) := NormedAlgebra.restrictScalars ℚ ℝ (Carrier Q)
      exact ((Commute.refl Qop).smul_left s).exp_left.eq
    rw [hQcomm, ← hcomm_M]
    noncomm_ring
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) t 0
  have hg0 : g 0 = F.removal p := by
    simp only [g, M, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hg0] at hg_const
  unfold exponential
  calc
    NormedSpace.exp (t • Qop) * F.removal p * NormedSpace.exp ((-t) • Qop)
        = NormedSpace.exp (t • Qop) * g t * NormedSpace.exp ((-t) • Qop) := by rw [hg_const]
    _ = (NormedSpace.exp (t • Qop) * NormedSpace.exp ((-t) • Qop)) * M t *
          (NormedSpace.exp (t • Qop) * NormedSpace.exp ((-t) • Qop)) := by
          dsimp only [g]; simp only [mul_assoc]
    _ = M t := by rw [exp_real_smul_mul_neg Qop t, one_mul, mul_one]

end CarConjugation

section CfcHyperbolic

variable {Q : Type} [Fintype Q] [DecidableEq Q]

private lemma hermitian_cfc_unfold (H : Mat Q) (hH : H.IsHermitian) (f : ℝ → ℝ) :
    cfc f H = (hH.eigenvectorUnitary : Mat Q) *
      diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * star (hH.eigenvectorUnitary : Mat Q) := by
  rw [hH.cfc_eq]
  change (hH.eigenvectorUnitary : Mat Q) *
    diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) * star (hH.eigenvectorUnitary : Mat Q) = _
  rfl

theorem exp_real_smul_eq_cfc (H : Mat Q) (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp (t • H) = cfc (fun h : ℝ => Real.exp (t * h)) H := by
  let V := hH.eigenvectorUnitary
  have hV_unit : IsUnit (V : Mat Q) := ⟨⟨V.val, star V.val, V.property.2, V.property.1⟩, rfl⟩
  have hV_inv : (V : Mat Q)⁻¹ = star (V : Mat Q) := Matrix.inv_eq_left_inv V.property.1
  have hH_eq : H = V.val * diagonal (fun i => (hH.eigenvalues i : ℂ)) * star V.val := by
    have := hH.spectral_theorem
    exact this
  have hspec : t • H = V.val * diagonal (fun i => ((t * hH.eigenvalues i : ℝ) : ℂ)) * V.val⁻¹ := by
    rw [hV_inv]
    conv_lhs => rw [hH_eq]
    rw [← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  rw [hspec, Matrix.exp_conj _ _ hV_unit, Matrix.exp_diagonal, hV_inv, hermitian_cfc_unfold H hH]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.coe_exp]
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
  · simp [hij]

theorem cfc_mul_hermitian (H : Mat Q) (hH : H.IsHermitian) (f g : ℝ → ℝ) :
    cfc f H * cfc g H = cfc (fun h => f h * g h) H := by
  rw [hermitian_cfc_unfold H hH f, hermitian_cfc_unfold H hH g, hermitian_cfc_unfold H hH]
  let V := hH.eigenvectorUnitary
  have hV : star V.val * V.val = 1 := V.property.1
  calc
    (V.val * diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * star V.val) *
        (V.val * diagonal (fun i => (g (hH.eigenvalues i) : ℂ)) * star V.val)
        = V.val * (diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) *
            ((star V.val * V.val) * diagonal (fun i => (g (hH.eigenvalues i) : ℂ)))) * star V.val := by
          simp only [Matrix.mul_assoc]
    _ = V.val * diagonal (fun i => ((f (hH.eigenvalues i) * g (hH.eigenvalues i) : ℝ) : ℂ)) * star V.val := by
          rw [hV, one_mul, Matrix.diagonal_mul_diagonal]
          congr 2
          ext i
          simp

theorem cfc_add_hermitian (H : Mat Q) (hH : H.IsHermitian) (f g : ℝ → ℝ) :
    cfc f H + cfc g H = cfc (fun h => f h + g h) H := by
  rw [hermitian_cfc_unfold H hH f, hermitian_cfc_unfold H hH g, hermitian_cfc_unfold H hH]
  rw [← add_mul, ← mul_add]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

theorem cfc_sub_hermitian (H : Mat Q) (hH : H.IsHermitian) (f g : ℝ → ℝ) :
    cfc f H - cfc g H = cfc (fun h => f h - g h) H := by
  rw [hermitian_cfc_unfold H hH f, hermitian_cfc_unfold H hH g, hermitian_cfc_unfold H hH]
  rw [← sub_mul, ← mul_sub]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

theorem cfc_smul_hermitian (H : Mat Q) (hH : H.IsHermitian) (a : ℝ) (f : ℝ → ℝ) :
    a • cfc f H = cfc (fun h => a * f h) H := by
  rw [hermitian_cfc_unfold H hH f, hermitian_cfc_unfold H hH, ← smul_mul_assoc, ← mul_smul_comm]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  · simp [hij]

theorem cfc_one_hermitian (H : Mat Q) (hH : H.IsHermitian) :
    cfc (fun _ : ℝ => (1 : ℝ)) H = 1 := by
  rw [hermitian_cfc_unfold H hH]
  have hd : diagonal (fun _ : Q => ((1 : ℝ) : ℂ)) = (1 : Mat Q) := by
    simp
  rw [hd, mul_one]
  exact hH.eigenvectorUnitary.property.2

theorem cfc_id_hermitian (H : Mat Q) (hH : H.IsHermitian) :
    cfc (fun h : ℝ => h) H = H := by
  rw [hermitian_cfc_unfold H hH]
  exact hH.spectral_theorem.symm

theorem cfc_cosh_eq_half_exp (H : Mat Q) (hH : H.IsHermitian) (t : ℝ) :
    cfc (fun h : ℝ => Real.cosh (t * h)) H =
      (1 / 2 : ℝ) • (NormedSpace.exp (t • H) + NormedSpace.exp ((-t) • H)) := by
  rw [exp_real_smul_eq_cfc H hH t, exp_real_smul_eq_cfc H hH (-t),
    cfc_add_hermitian H hH, cfc_smul_hermitian H hH]
  congr 1; funext h
  rw [Real.cosh_eq, neg_mul]
  ring

theorem cfc_sinh_eq_half_exp (H : Mat Q) (hH : H.IsHermitian) (t : ℝ) :
    cfc (fun h : ℝ => Real.sinh (t * h)) H =
      (1 / 2 : ℝ) • (NormedSpace.exp (t • H) - NormedSpace.exp ((-t) • H)) := by
  rw [exp_real_smul_eq_cfc H hH t, exp_real_smul_eq_cfc H hH (-t),
    cfc_sub_hermitian H hH, cfc_smul_hermitian H hH]
  congr 1; funext h
  rw [Real.sinh_eq, neg_mul]
  ring

theorem cfc_cosh_inv_mul_cosh (H : Mat Q) (hH : H.IsHermitian) (t : ℝ) :
    cfc (fun h : ℝ => (Real.cosh (t * h))⁻¹) H * cfc (fun h : ℝ => Real.cosh (t * h)) H = 1 := by
  rw [cfc_mul_hermitian H hH, ← cfc_one_hermitian H hH]
  congr 1; funext h
  exact inv_mul_cancel₀ (Real.cosh_pos _).ne'

theorem cfc_cosh_inv_mul_sinh (H : Mat Q) (hH : H.IsHermitian) (t : ℝ) :
    cfc (fun h : ℝ => (Real.cosh (t * h))⁻¹) H * cfc (fun h : ℝ => Real.sinh (t * h)) H =
      cfc (fun h : ℝ => Real.tanh (t * h)) H := by
  rw [cfc_mul_hermitian H hH]
  congr 1; funext h
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_inv_mul]

theorem cfc_one_add_exp_mul_half_tanh (H : Mat Q) (hH : H.IsHermitian) (u : ℝ) :
    (1 + NormedSpace.exp (u • H)) *
      cfc (fun h : ℝ => (1 + Real.tanh (u * h / 2)) / 2) H =
      NormedSpace.exp (u • H) := by
  rw [← cfc_one_hermitian H hH, exp_real_smul_eq_cfc H hH u,
    cfc_add_hermitian H hH, cfc_mul_hermitian H hH]
  congr 1; funext h
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have he : Real.exp (u * h / 2) ≠ 0 := (Real.exp_pos _).ne'
  have h2 : Real.exp (u * h) = Real.exp (u * h / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hpos : Real.exp (u * h / 2) + (Real.exp (u * h / 2))⁻¹ ≠ 0 := by positivity
  rw [h2]
  field_simp [he, hpos]
  ring

theorem cfc_one_add_exp_inv (H : Mat Q) (hH : H.IsHermitian) (u : ℝ) :
    cfc (fun h : ℝ => (1 + Real.exp (u * h))⁻¹) H * (1 + NormedSpace.exp (u • H)) = 1 := by
  rw [← cfc_one_hermitian H hH, exp_real_smul_eq_cfc H hH u,
    cfc_add_hermitian H hH, cfc_mul_hermitian H hH]
  congr 1; funext h
  have hpos : 0 < 1 + Real.exp (u * h) := by positivity
  exact inv_mul_cancel₀ hpos.ne'

theorem trace_cfc_hermitian (H : Mat Q) (hH : H.IsHermitian) (f : ℝ → ℝ) :
    Matrix.trace (cfc f H) = ∑ i : Q, (f (hH.eigenvalues i) : ℂ) := by
  rw [hermitian_cfc_unfold H hH f, Matrix.trace_mul_cycle, hH.eigenvectorUnitary.property.1,
    one_mul, Matrix.trace_diagonal]

theorem hasDerivAt_trace_log_cosh (H : Mat Q) (hH : H.IsHermitian) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ => (Matrix.trace (cfc (fun h : ℝ => Real.log (Real.cosh (t * h / 2))) H)).re / 2)
      ((Matrix.trace (H * cfc (fun h : ℝ => Real.tanh (u * h / 2)) H)).re / 4) u := by
  have hfun : (fun t : ℝ => (Matrix.trace (cfc (fun h : ℝ => Real.log (Real.cosh (t * h / 2))) H)).re / 2) =
      fun t : ℝ => ∑ i : Q, Real.log (Real.cosh (t * hH.eigenvalues i / 2)) / 2 := by
    funext t
    rw [trace_cfc_hermitian H hH, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.sum_div]
  have hval : (Matrix.trace (H * cfc (fun h : ℝ => Real.tanh (u * h / 2)) H)).re / 4 =
      ∑ i : Q, hH.eigenvalues i * Real.tanh (u * hH.eigenvalues i / 2) / 4 := by
    have hmul : H * cfc (fun h : ℝ => Real.tanh (u * h / 2)) H =
        cfc (fun h : ℝ => h * Real.tanh (u * h / 2)) H := by
      conv_lhs => arg 1; rw [← cfc_id_hermitian H hH]
      exact cfc_mul_hermitian H hH (fun h : ℝ => h) (fun h : ℝ => Real.tanh (u * h / 2))
    rw [hmul, trace_cfc_hermitian H hH, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.sum_div]
  rw [hfun, hval]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hlin : HasDerivAt (fun t : ℝ => t * hH.eigenvalues i / 2) (hH.eigenvalues i / 2) u := by
    simpa [one_mul] using ((hasDerivAt_id u).mul_const (hH.eigenvalues i)).div_const 2
  have hcosh : HasDerivAt (fun t : ℝ => Real.cosh (t * hH.eigenvalues i / 2))
      (Real.sinh (u * hH.eigenvalues i / 2) * (hH.eigenvalues i / 2)) u :=
    (Real.hasDerivAt_cosh _).comp u hlin
  have hlog : HasDerivAt (fun t : ℝ => Real.log (Real.cosh (t * hH.eigenvalues i / 2)))
      ((Real.sinh (u * hH.eigenvalues i / 2) * (hH.eigenvalues i / 2)) /
        Real.cosh (u * hH.eigenvalues i / 2)) u :=
    hcosh.log (Real.cosh_pos _).ne'
  refine (hlog.div_const 2).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

end CfcHyperbolic

end
end TargetAuxiliaryPositive
