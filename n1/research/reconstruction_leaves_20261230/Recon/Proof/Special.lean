import Recon.Proof.TableTools

/-!
# The node `Special`: spaces, weights and closedness of the special fields

Each field is a contraction `two`, `three` of explicit types, so the space and the weights are numbers.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free.Tab

theorem r0_pow (i : ℕ) : r0 (μb 1 ^ i) = μb 1 ^ i := by rw [map_pow, r0_μb1]
theorem r0μ (α) (i : ℕ) : r0 (μ α ^ i) = μ α ^ i := by rw [map_pow, r0_μ]

theorem sum_perm {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) : ∑ π, f π = f 1 + f (Equiv.swap 0 1) + f (Equiv.swap 0 2) +
    f (Equiv.swap 1 2) + f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  have : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [this]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; simp only [add_assoc]

/-- `K` is a sixth of the contraction. -/
theorem sK_eq : th 0 0 0 (μ 1) (μ 1) (μ 1) = (6 : ℂ) • sK := by
  have e (c d) : lam c (μ 1) * lam d (μ 1) = -(lam d (μ 1) * lam c (μ 1)) := od_od _ _
  have e₁ (c d x) : lam c (μ 1) * (lam d (μ 1) * x) = -(lam d (μ 1) * (lam c (μ 1) * x)) := by rw [← mul_assoc, e, neg_mul, mul_assoc]
  have v : (Equiv.swap (0 : Fin 3) 1) 2 = 2 ∧ (Equiv.swap (0 : Fin 3) 2) 1 = 1 ∧ (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  rw [th, sum_perm]
  simp only [lt0, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide), Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 2 by decide),
    Equiv.Perm.sign_swap (show (1 : Fin 3) ≠ 2 by decide), Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, v.1, v.2.1, v.2.2,
    Equiv.Perm.one_apply, Equiv.Perm.sign_one, sK, mul_assoc]
  simp only [e 1 0, e 2 1, e 2 0, e₁ 1 0, e₁ 2 0, e₁ 2 1, mul_neg, neg_neg]
  push_cast
  module

theorem vfS_pol (p q a b i j : ℕ) : vfS p q (mo a b i j) =
    ((a.descFactorial p * (b + 1).descFactorial q : ℂ) - (a + 1).descFactorial p * b.descFactorial q) •
        mo (a + 1 - p) (b + 1 - q) i (j + 2 - p - q) := by
  let m : Fin 2 ⊕ Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim ![a, b] ![i, j])
  have h : mo a b i j = MvPolynomial.basisMonomials (Fin 2 ⊕ Fin 2) ℂ m := by
    rw [MvPolynomial.coe_basisMonomials]; beta_reduce
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
    simp [m, Fin.prod_univ_two]
  rw [h, vfS, Basis.constr_basis]
  simp [m, mo, mul_assoc]

theorem vf_tw (m n : ℕ) (p q : Spin) : vf m n (tw 0 0 p q) = tw 0 0 p (vfS m n q) + tw 0 0 (vfS m n p) q := by
  simp only [tw, lt0, map_sum, vf_mul, vf_lam, Finset.sum_add_distrib]

/-- `flow` of `Special`. -/
theorem flow : vf 1 2 sG = (4 : ℂ) • sZ 0 := by
  have g : sG = tw 0 0 (mo 1 0 0 0) (mo 2 1 0 2) - tw 0 0 (mo 0 1 0 0) (mo 3 0 0 2) := by
    simp only [sG, Finset.sum_sub_distrib, tw, lt0]; congr! 5 <;> ring
  have z : sZ 0 = tw 0 0 (mo 1 0 0 0) (mo 2 0 0 1) := by
    simp only [sZ, tw, lt0]; congr! 3 <;> ring
  rw [g, z, map_sub, vf_tw, vf_tw, vfS_pol, vfS_pol, vfS_pol, vfS_pol]
  simp only [tw_smul₁, tw_smul₂]
  norm_num [Nat.descFactorial]

/-! ## The fields as contractions of types -/

theorem S_eq : sS = two (ty 0 1 0 0 0) (ty 0 0 1 0 0) := by rw [two_ty]; simp only [sS, tw, lt0]; congr! 3 <;> ring
theorem Z0_eq : sZ 0 = two (ty 0 1 0 0 0) (ty 0 2 0 0 1) := by rw [two_ty]; simp only [sZ, tw, lt0]; congr! 3 <;> ring
theorem Z1_eq : sZ 1 = two (ty 0 0 1 0 0) (ty 0 0 2 0 1) := by rw [two_ty]; simp only [sZ, tw, lt0]; congr! 3 <;> ring
theorem A_eq : sA = two (ty 0 1 0 0 0) (ty 3 1 0 0 3) := by rw [two_ty]; simp only [sA, tw, lt0, lt3]; congr! 3 <;> ring
theorem B_eq : sB = two (ty 0 2 0 0 1) (ty 3 0 0 0 2) := by rw [two_ty]; simp only [sB, tw, lt0, lt3]; congr! 3 <;> ring
theorem P_eq : sP = two (ty 0 2 0 0 1) (ty 0 1 1 0 1) := by rw [two_ty]; simp only [sP, tw, lt0]; congr! 3 <;> ring
theorem G_eq : sG = two (ty 0 1 0 0 0) (ty 0 2 1 0 2) - two (ty 0 0 1 0 0) (ty 0 3 0 0 2) := by
  rw [two_ty, two_ty]; simp only [sG, Finset.sum_sub_distrib, tw, lt0]; congr! 5 <;> ring
theorem U_eq : sU = three (ty 0 1 0 0 0) (ty 0 1 0 0 0) (ty 3 0 0 0 2) := by 
  rw [three_ty, show mo 1 0 0 0 = μ 0 by simp [mo], show mo 0 0 0 2 = μb 1 ^ 2 by simp [mo]]; rfl
theorem K_eq : sK = (6 : ℂ)⁻¹ • three (ty 0 0 1 0 0) (ty 0 0 1 0 0) (ty 0 0 1 0 0) := by
  rw [three_ty, show mo 0 1 0 0 = μ 1 by simp [mo], sK_eq, inv_smul_smul₀ (by norm_num)]

end Recon.Free.Tab

namespace Recon.Free
open Tab

/-- **The special fields.** -/
theorem special : Special where
  S := by rw [S_eq]; exact two_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt])
  S2 := by
    have h : sS ∈ Low 6 := by rw [S_eq]; exact two_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt])
    rw [low_eq] at h ⊢
    exact ⟨mul_mem (by rintro a ⟨h₁, h₂⟩ b ⟨h₃, h₄⟩; exact ⟨by omega, by omega⟩) h.1 h.1,
      mem_inv fun R hR => by rw [map_mul, of_inv h.2 hR]⟩
  K := by
    refine ⟨?_, ?_, ?_⟩
    · rw [K_eq]; exact Submodule.smul_mem _ _ (three_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt]))
    · simp only [sK, map_mul, red_lam, r0_μ]
    · simp only [sK, map_mul, par_lam]; noncomm_ring
  U := by
    refine ⟨?_, ?_⟩
    · rw [U_eq]; exact three_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt])
    · simp only [sU, map_sum, map_smul, map_mul, red_lam, red_Fbar, r0_μ, r0_pow]
  G := by
    refine ⟨?_, ?_⟩
    · rw [G_eq]
      exact sub_mem
          (two_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt])) (two_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt]))
    · simp only [sG, map_sum, map_sub, map_mul, red_lam, r0_μ, r0_pow, r0μ]
  P := by
    refine ⟨?_, ?_⟩
    · rw [P_eq]; exact two_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt])
    · simp only [sP, map_sum, map_mul, red_lam, r0_μ, r0_μb1, r0μ]
  Z h := by
    fin_cases h
    · change sZ 0 ∈ _ ∧ RW 1 (sZ 0) ∧ LW (-3) (sZ 0)
      rw [Z0_eq]
      exact ⟨two_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt]), rw_two _ _, lw_two _ _⟩
    · change sZ 1 ∈ _ ∧ RW 1 (sZ 1) ∧ LW 3 (sZ 1)
      rw [Z1_eq]
      exact ⟨two_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt]), rw_two _ _, lw_two _ _⟩
  A := by
    rw [A_eq]
    exact ⟨two_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt]), lw_two _ _, rw_two _ _⟩
  B := by
    rw [B_eq]
    exact ⟨two_low (by simp [ty_good]) (by simp [ty_good]) (by simp [ty_wt]), lw_two _ _, rw_two _ _⟩
  flow := flow

example : Special := special
end Recon.Free
#print axioms Recon.Free.special
