import Recon.Proof.FlowTools
import Recon.Proof.Cut
import Recon.Stmt.FreeScalar

/-!
# The integral in the node `FlowK`

`sF α n u x`: the right side of `ContractK`. The contraction meets only `F̄`, so the fields `G`, `P` give nothing and `U` gives two letters `λ`.
In the integral with the factor `z₁` only the order zero of the Taylor polynomials contributes.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- The contraction with the component `c` of `F̄`. -/
def aK (α : Fin 2) (u : E4) (c : Fin 3) : Module.End ℂ Alg := annE (ct u (μ α * μ 1) ∘ₗ .snd ℂ _ _ ∘ₗ .proj c)
/-- The right side of `ContractK`. -/
def sF (α : Fin 2) (n : ℕ) (u : E4) (x : Alg) : Alg := -∑ c : Fin 3, lam (c + 1) (t0 n u * μ 1) * lam (c + 2) (t0 n u * μ 1) * aK α u c x

theorem isDer_aK (α u c) : IsDer 1 (aK α u c) := isDer_annE _
theorem aK_mul (α u c) (x y : Alg) : aK α u c (x * y) = x * aK α u c y + aK α u c x * y := by simpa using isDer_aK α u c x y
@[simp] theorem aK_lam (α u c d p) : aK α u c (lam d p) = 0 := annE_od' _ _
@[simp] theorem aK_Fbar (α u c d p) : aK α u c (Fbar d p) = algebraMap ℂ _ (if d = c then ct u (μ α * μ 1) p else 0) := by
  refine (annE_ev' _ _).trans (congrArg _ ?_)
  by_cases h : d = c
  · subst h; simp
  · simp [h, Pi.single_eq_of_ne' h]

theorem aK_G (α u c) : aK α u c sG = 0 := by simp [sG, aK_mul]
theorem aK_P (α u c) : aK α u c sP = 0 := by simp [sP, aK_mul]

theorem lam_anti (c d p q) : lam c p * lam d q = -(lam d q * lam c p) := od_od _ _

theorem sum_perm3 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) : ∑ π, f π = f 1 + f (Equiv.swap 0 1) + f (Equiv.swap 0 2) +
    f (Equiv.swap 1 2) + f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  have : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [this]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; simp only [add_assoc]

theorem aK_U (α u) (c : Fin 3) : aK α u c sU = (2 * ct u (μ α * μ 1) (μb 1 ^ 2)) • (lam (c + 1) (μ 0) * lam (c + 2) (μ 0)) := by
  have v : (Equiv.swap (0 : Fin 3) 1) 2 = 2 ∧ (Equiv.swap (0 : Fin 3) 2) 1 = 1 ∧ (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  rw [sU, sum_perm3]
  simp only [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide), Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 2 by decide),
    Equiv.Perm.sign_swap (show (1 : Fin 3) ≠ 2 by decide), Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, v.1, v.2.1, v.2.2,
    Equiv.Perm.one_apply, Equiv.Perm.sign_one, map_add, map_smul, aK_mul, aK_lam, aK_Fbar, zero_mul, mul_zero, add_zero]
  have a := lam_anti 1 0 (μ 0) (μ 0)
  have b := lam_anti 2 0 (μ 0) (μ 0)
  have d := lam_anti 2 1 (μ 0) (μ 0)
  rw [a, b, d]
  fin_cases c <;> simp [Algebra.algebraMap_eq_smul_one, a, b, d] <;> module

theorem ct_two (pp : PropPlus) (α u) : ct u (μ α * μ 1) (μb 1 ^ 2) = 2 * (starRingEnd ℂ (z u α) * starRingEnd ℂ (z u 1)) / ((‖u‖ : ℂ) ^ 2) ^ 3 := by
  have := ct_mo pp u α 1 (i := 0) (j := 0) (k := 2) (e := 0) rfl
  simpa [mo3] using this

/-- Two letters `λ`, bilinear in their polynomials. -/
def ll (c d : Fin 3) (y : Alg) : Spin →ₗ[ℂ] Spin →ₗ[ℂ] Alg :=
  ((LinearMap.mul ℂ Alg).compl₁₂ (lamL c ∘ₗ .mulRight ℂ (μ 1)) (lamL d ∘ₗ .mulRight ℂ (μ 1))).compr₂ (.mulRight ℂ y)
theorem ll_apply (c d y p q) : ll c d y p q = lam c (p * μ 1) * lam d (q * μ 1) * y := rfl

/-- The square of `∑ a_c b_c` for six elements that anticommute. -/
theorem sq_gen (a b : Fin 3 → Alg) (aa : ∀ c d, a c * a d = -(a d * a c)) (bb : ∀ c d, b c * b d = -(b d * b c))
    (ba : ∀ c d, b c * a d = -(a d * b c)) :
    ∑ c : Fin 3, b (c + 1) * b (c + 2) * (a (c + 1) * a (c + 2)) = -((2 : ℂ)⁻¹ • ((∑ c, a c * b c) * ∑ c, a c * b c)) := by
  have z (c) : a c * a c = 0 := by
    have h : (2 : ℂ) • (a c * a c) = 0 := by rw [two_smul]; nth_rw 1 [aa c c]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  have t (c d) : b c * b d * (a c * a d) = -(a c * b c * (a d * b d)) := by
    calc _ = b c * (b d * a c) * a d := by simp only [mul_assoc]
      _ = -(b c * a c * (b d * a d)) := by rw [ba d c]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = _ := by rw [ba c c, ba d d]; simp only [mul_neg, neg_mul, neg_neg]
  have s (c d) : a c * b c * (a d * b d) = a d * b d * (a c * b c) := by
    have h : b c * b d * (a c * a d) = b d * b c * (a d * a c) := by rw [bb c d, aa c d, neg_mul_neg]
    rw [t, t] at h; exact neg_injective h
  have o (c) : a c * b c * (a c * b c) = 0 := by
    have h := t c c
    rw [z, mul_zero] at h; exact neg_eq_zero.1 h.symm
  simp only [Fin.sum_univ_three, mul_add, add_mul, o, t]
  rw [s 1 0, s 2 0, s 2 1]
  simp only [Fin.isValue, zero_add, show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl]
  rw [s 2 0]
  module

/-- The products of the letters that remain. -/
theorem sq : ∑ c : Fin 3, ll (c + 1) (c + 2) (lam (c + 1) (μ 0) * lam (c + 2) (μ 0)) 1 1 = -((2 : ℂ)⁻¹ • (sS * sS)) := by
  simp only [ll_apply, one_mul]
  exact sq_gen (fun c => lam c (μ 0)) (fun c => lam c (μ 1)) (fun _ _ => lam_anti _ _ _ _) (fun _ _ => lam_anti _ _ _ _) fun _ _ => lam_anti _ _ _ _

variable {κ : ℂ}

theorem sF_eq (pp : PropPlus) (α n u) (x y z₀ : ℂ) : sF α n u (x • sU + y • sG + z₀ • sP) =
    (-(x * 4 * (starRingEnd ℂ (z u α) * starRingEnd ℂ (z u 1)) / ((‖u‖ : ℂ) ^ 2) ^ 3)) •
      ∑ c : Fin 3, ll (c + 1) (c + 2) (lam (c + 1) (μ 0) * lam (c + 2) (μ 0)) (t0 n u) (t0 n u) := by
  simp only [sF, map_add, map_smul, aK_G, aK_P, aK_U, ct_two pp, smul_zero, add_zero, ll_apply, mul_smul_comm, ← Finset.smul_sum, smul_smul, ←
  neg_smul]
  congr 1; ring

/-- The integral with the right side of `ContractK`. -/
theorem flowK_pure (C : Cut) (s : Sph κ) (pp : PropPlus) (n : ℕ) (x y z₀ : ℂ) (ℓ : Alg →ₗ[ℂ] ℂ) :
    ∫ u, z u 1 * (dcut 0 u * ℓ (sF 1 n u (x • sU + y • sG + z₀ • sP)) - dcut 1 u * ℓ (sF 0 n u (x • sU + y • sG + z₀ • sP))) = κ * x * ℓ
        (sS * sS) := by
  let m : Spin →ₗ[ℂ] Spin →ₗ[ℂ] ℂ := (∑ c : Fin 3, ll (c + 1) (c + 2) (lam (c + 1) (μ 0) * lam (c + 2) (μ 0))).compr₂ ℓ
  have hm (p q) : m p q = ℓ (∑ c : Fin 3, ll (c + 1) (c + 2) (lam (c + 1) (μ 0) * lam (c + 2) (μ 0)) p q) := by
    simp only [m, LinearMap.compr₂_apply, LinearMap.sum_apply]
  have h := (two_t0 C s 0 1 n m).2
  have E : (fun u => z u 1 * (dcut 0 u * ℓ (sF 1 n u (x • sU + y • sG + z₀ • sP)) - dcut 1 u * ℓ (sF 0 n u (x • sU + y • sG + z₀ • sP)))) =
      fun u => (-(x * 4)) * (kern 0 1 0 1 u * m (t0 n u) (t0 n u)) := by
    funext u
    rw [sF_eq pp, sF_eq pp, map_smul, map_smul, ← hm, smul_eq_mul, smul_eq_mul, kern, shl]
    simp only [pow_zero, pow_one, one_mul, zero_add, Nat.reduceAdd]; ring
  rw [E, integral_const_mul, h, hm, sq, map_neg, map_smul, smul_eq_mul]
  norm_num [Nat.factorial]; ring

end Recon.Free
