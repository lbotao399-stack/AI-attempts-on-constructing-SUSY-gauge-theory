import Recon.Proof.WordTools

/-! # Node `Weight`: what the maps of the free multiplet do with the weights of the rotations -/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

variable (w : ℂˣ) (p : Spin)

theorem rS_dg_μ (α) : rS (Sl2.dg w, 1) (μ α) = (![((w⁻¹ : ℂˣ) : ℂ), w] α) • μ α := by
  rw [rS_μ]; fin_cases α <;> simp [Sl2.dg, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
theorem rS_dg_μb (α) : rS (1, Sl2.dg w) (μb α) = (![((w⁻¹ : ℂˣ) : ℂ), w] α) • μb α := by
  rw [rS_μb]; fin_cases α <;> simp [Sl2.dg, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem r0_left (A) : r0 (rS (A, 1) p) = rS (A, 1) (r0 p) := by
  have : r0.comp (rS (A, 1)) = (rS (A, 1)).comp r0 := MvPolynomial.algHom_ext fun i => by
    rcases i with α | α
    · change r0 (rS _ (μ α)) = rS _ (r0 (μ α))
      rw [r0_μ, rS_μ, map_sum]; simp only [map_smul, r0_μ]
    · change r0 (rS _ (μb α)) = rS _ (r0 (μb α))
      rw [rS_μb_left]
      fin_cases α
      · exact (r0_μb0).trans ((congrArg _ r0_μb0).trans (map_zero _)).symm
      · exact (r0_μb1).trans ((congrArg _ r0_μb1).trans (rS_μb_left A 1)).symm
  exact AlgHom.congr_fun this p
theorem r0_right : r0 (rS (1, Sl2.dg w) p) = rS (1, Sl2.dg w) (r0 p) := by
  have : r0.comp (rS (1, Sl2.dg w)) = (rS (1, Sl2.dg w)).comp r0 := MvPolynomial.algHom_ext fun i => by
    rcases i with α | α
    · change r0 (rS _ (μ α)) = rS _ (r0 (μ α))
      rw [r0_μ, rS_μ_right, r0_μ]
    · change r0 (rS _ (μb α)) = rS _ (r0 (μb α))
      rw [rS_dg_μb, map_smul]
      fin_cases α
      · refine Eq.trans ?_ ((congrArg _ r0_μb0).trans (map_zero _)).symm
        exact (congrArg _ r0_μb0).trans (smul_zero _)
      · exact (congrArg _ r0_μb1).trans ((congrArg _ r0_μb1).trans (rS_dg_μb w 1)).symm
  exact AlgHom.congr_fun this p

/-- The division by `μ̄_-` raises the dotted weight by one. -/
theorem rS_div : rS (1, Sl2.dg w) (div p) = (w : ℂ) • div (rS (1, Sl2.dg w) p) := by
  have e := congrArg (fun q => div (rS (1, Sl2.dg w) q)) (mul_div p)
  beta_reduce at e
  rw [map_mul, rS_dg_μb, map_sub, map_sub, ← r0_right, div_r0, sub_zero, smul_mul_assoc, map_smul, div_mul] at e
  rw [← e, smul_smul]; simp

theorem par_eq' (r : ℕ) {a b : ℕ} (e : a + b = r) {p : Spin} (hp : p ∈ Bi a b) : rS (Sl2.dg (-1), 1) (rS (1, Sl2.dg (-1)) p) = (-1 : ℂ) ^ r • p := by
  have h (α) : rS (Sl2.dg (-1), 1) (rS (1, Sl2.dg (-1)) (μ α)) = -μ α := by rw [rS_μ_right, rS_dg_μ]; fin_cases α <;> simp
  have h' (α) : rS (Sl2.dg (-1), 1) (rS (1, Sl2.dg (-1)) (μb α)) = -μb α := by rw [rS_dg_μb, map_smul, rS_μb_left]; fin_cases α <;> simp
  subst e
  refine bi_ind (C := fun p => rS (Sl2.dg (-1), 1) (rS (1, Sl2.dg (-1)) p) = (-1 : ℂ) ^ (a + b) • p) (by simp)
    (fun p q hp hq => by beta_reduce at *; rw [map_add, map_add, hp, hq, smul_add]) (fun m r e e' => ?_) hp
  beta_reduce
  rw [monomial_eq', ← MvPolynomial.smul_eq_C_mul]
  simp only [map_smul, map_mul, map_pow, h, h']
  rw [smul_comm]
  congr 1
  rw [neg_pow (μ 0), neg_pow (μ 1), neg_pow (μb 0), neg_pow (μb 1), MvPolynomial.smul_eq_C_mul, ← e, ← e']
  simp only [map_mul, map_pow, map_neg, map_one, pow_add]
  ring

theorem weight : Weight where
  red_left A := alg_ext (φ := red.comp (rotA (A, 1))) (ψ := (rotA (A, 1)).comp red) (fun _ _ => by simp [r0_left]) (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ => by simp [r0_left])
  red_right w := alg_ext (φ := red.comp (rotA (1, Sl2.dg w))) (ψ := (rotA (1, Sl2.dg w)).comp red)
    (fun _ _ => by simp [r0_right]) (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ => by simp [r0_right])
  Qb r x h w := by
    have e (p) : rS (1, Sl2.dg w) (μb 0 * p) = ((w⁻¹ : ℂˣ) : ℂ) • (μb 0 * rS (1, Sl2.dg w) p) := by rw [map_mul, rS_dg_μb, smul_mul_assoc]; rfl
    rw [der_comp (isDer_Qb 0) (isDer_Qb 0) (φ := rotA (1, Sl2.dg w)) (fun x => sub_sg _ _ _ x) ((w⁻¹ : ℂˣ) : ℂ) (fun _ _ => by simp)
      (fun _ _ => by rw [Qb_lamb, rotA_Fbar, e, Fbar_smul, rotA_lamb, Qb_lamb])
      (fun _ _ => by rw [Qb_Ff, rotA_lam, e, lam_smul, rotA_Ff, Qb_Ff]) (fun _ _ => by simp),
      h w, map_smul, smul_smul, ← Units.val_mul, _root_.zpow_sub_one, mul_comm]
  hom r x h w := by
    rw [der_comp isDer_hom isDer_hom (φ := rotA (1, Sl2.dg w)) (fun x => sub_sg _ _ _ x) (w : ℂ)
      (fun _ _ => by rw [hom_lam, rotA_Ff, rS_div, Ff_smul, rotA_lam, hom_lam]) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun _ _ => by rw [hom_Fbar, rotA_lamb, rS_div, lamb_smul, rotA_Fbar, hom_Fbar]),
      h w, map_smul, smul_smul, ← Units.val_mul, _root_.zpow_add_one, mul_comm]
  par x hx := by
    let φ : Alg →ₐ[ℂ] Alg := (rotA (Sl2.dg (-1), 1)).comp (rotA (1, Sl2.dg (-1)))
    have s (n : ℕ) : (-1 : ℂ) ^ (n + 1 + n) = -1 := Odd.neg_one_pow ⟨n, by ring⟩
    have s' (n : ℕ) : (-1 : ℂ) ^ (n + 2 + n) = 1 := Even.neg_one_pow ⟨n + 1, by ring⟩
    refine wd_le (P := LinearMap.eqLocus par.toLinearMap φ.toLinearMap) (fun L hL _ => ?_) hx
    change par (word L) = φ (word L)
    induction L with
    | nil => simp
    | cons l L ih =>
      rw [word_cons, map_mul, map_mul, ih (fun l hl => hL l (by simp [hl])) trivial]
      congr 1
      refine letter_ind (C := fun _ x => par x = φ x) (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_) (fun c n p hp => ?_)
        (hL l (by simp)) <;>
        simp only [φ, AlgHom.comp_apply, rotA_lam, rotA_lamb, rotA_Ff, rotA_Fbar, par_lam, par_lamb, par_Ff, par_Fbar]
      · rw [par_eq' _ rfl hp, s, lam_smul, neg_one_smul]
      · rw [par_eq' (n + 1 + n) (by ring) hp, s, lamb_smul, neg_one_smul]
      · rw [par_eq' _ rfl hp, s', one_smul]
      · rw [par_eq' (n + 2 + n) (by ring) hp, s', one_smul]

example : Weight := weight

end Recon.Free
#print axioms Recon.Free.weight
