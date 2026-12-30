import Recon.Proof.ProductGen
/-! `red (ope n u · x)` on products of two letters, and `Q` on letters. -/
noncomputable section
open LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel Recon.Free
namespace Recon.FreeP
def rE : Lett →ₗ[ℂ] Lett := cw (.prodMap 0 r0.toLinearMap)
def rO : Lett →ₗ[ℂ] Lett := cw (.prodMap r0.toLinearMap 0)
def tt (n : ℕ) (u : E4) : Spin :=
  ∑ k ∈ Finset.range (n + 1), MvPolynomial.C ((k.factorial : ℂ)⁻¹) * (∑ α, (.C (z u α) * μ α * μb 1 + .C (y u α) * μ α * μb 0)) ^ k
def T (n : ℕ) (u : E4) : Lett →ₗ[ℂ] Lett := cw (.prodMap (.mulLeft ℂ (tt n u)) (.mulLeft ℂ (tt n u)))
theorem red_def (x : Alg) : red x = sub rE rO x := rfl
theorem ope_raw (n u) (A V : Alg) : ope n u A V =
    sub ((T n u).coprod .id) ((T n u).coprod .id) (wick (-pair 1 u) (pair (-1) u) A (sub (.inr ℂ _ _) (.inr ℂ _ _) V)) := by
  unfold T tt; rfl
theorem ope_def (n u) (A V : Alg) : red (ope n u A V) =
    sub rE rO (sub ((T n u).coprod .id) ((T n u).coprod .id) (wick (-pair 1 u) (pair (-1) u) A (J V))) := by rw [red_def, ope_raw]

theorem r0μ (α) : r0 (μ α) = μ α := by simp only [r0, μ, MvPolynomial.aeval_X, Sum.elim_inl]
theorem r0b (α) : r0 (μb α) = ![0, μb 1] α := by simp only [r0, μb, MvPolynomial.aeval_X, Sum.elim_inr]
theorem r0C (r : ℂ) : r0 (MvPolynomial.C r) = MvPolynomial.C r := by rw [r0, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
theorem r0_tt (n u) : r0 (tt n u) = t0 n u := by
  unfold tt t0
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, r0C, map_sum, Fin.sum_univ_two]
  simp only [map_add, map_mul, r0C, r0μ, r0b, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
theorem r0_r0 (p : Spin) : r0 (r0 p) = r0 p := by
  have : r0.comp r0 = r0 := MvPolynomial.algHom_ext fun i => by
    rw [AlgHom.comp_apply]
    rcases i with i | i
    · change r0 (r0 (μ i)) = r0 (μ i); rw [r0μ, r0μ]
    · change r0 (r0 (μb i)) = r0 (μb i); rw [r0b]; fin_cases i
      · exact map_zero _
      · exact r0b 1
  exact AlgHom.congr_fun this p
theorem cw_cw (f g : Spin × Spin →ₗ[ℂ] Spin × Spin) : cw f ∘ₗ cw g = cw (f ∘ₗ g) := rfl
theorem iE : rE ∘ₗ rE = rE := by
  unfold rE; rw [cw_cw, LinearMap.prodMap_comp, LinearMap.zero_comp, show r0.toLinearMap ∘ₗ r0.toLinearMap = r0.toLinearMap from LinearMap.ext r0_r0]
theorem iO : rO ∘ₗ rO = rO := by
  unfold rO; rw [cw_cw, LinearMap.prodMap_comp, LinearMap.zero_comp, show r0.toLinearMap ∘ₗ r0.toLinearMap = r0.toLinearMap from LinearMap.ext r0_r0]
theorem single0 (c : Fin 3) : (Pi.single c ((0, 0) : Spin × Spin) : Lett) = 0 := Pi.single_zero _
theorem T_s (n u c p q) : T n u (Pi.single c (p, q)) = Pi.single c (tt n u * p, tt n u * q) := cw_single _ _ _
theorem rE_s (c p q) : rE (Pi.single c (p, q)) = Pi.single c (0, r0 q) := cw_single _ _ _
theorem rO_s (c p q) : rO (Pi.single c (p, q)) = Pi.single c (r0 p, 0) := cw_single _ _ _
theorem pr1 (ε : ℂ) (u : E4) (c : Fin 3) (p q : Spin) (l' : Lett) :
    pair ε u (Pi.single c (p, q)) l' = prop u (p * FreeModel.flip (l' c).2 + ε • (q * FreeModel.flip (l' c).1)) := by
  change ∑ c' : Fin 3, prop u (((Pi.single c (p, q) : Lett) c').1 * FreeModel.flip (l' c').2 + ε • (((Pi.single c (p, q) : Lett) c').2 * FreeModel.flip (l' c').1)) = _
  rw [Finset.sum_eq_single c (fun b _ h => by rw [Pi.single_eq_of_ne h]; simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, smul_zero, add_zero, map_zero])
    (fun h => absurd (Finset.mem_univ c) h), Pi.single_eq_same]
/-- The contraction with the entry `c` of `F̄`, of `λ`. -/
def aF (u : E4) (c : Fin 3) (p : Spin) : Lett →ₗ[ℂ] ℂ := ct u p ∘ₗ .snd ℂ _ _ ∘ₗ .proj c
def aL (u : E4) (c : Fin 3) (p : Spin) : Lett →ₗ[ℂ] ℂ := ct u p ∘ₗ .fst ℂ _ _ ∘ₗ .proj c
theorem p11 (u c p) : (-pair 1 u) (Pi.single c (p, 0)) = -aF u c p := LinearMap.ext fun l => by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, pr1, zero_mul, smul_zero, add_zero]; rfl
theorem p12 (u c p) : (-pair 1 u) (Pi.single c (0, p)) ∘ₗ rE = 0 := LinearMap.ext fun l => by
  rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.neg_apply, pr1, show (rE l c).1 = 0 from rfl, map_zero, mul_zero, zero_mul, smul_zero, add_zero, map_zero, neg_zero]; rfl
theorem p21 (u c p) : pair (-1) u (Pi.single c (0, p)) = -aL u c p := LinearMap.ext fun l => by
  rw [pr1, zero_mul, zero_add, neg_smul, one_smul, map_neg]; rfl
theorem p22 (u c p) : pair (-1) u (Pi.single c (p, 0)) ∘ₗ rO = 0 := LinearMap.ext fun l => by
  rw [LinearMap.comp_apply, pr1, show (rO l c).2 = 0 from rfl, map_zero, mul_zero, zero_mul, smul_zero, add_zero, map_zero]; rfl
theorem annE_neg (a : Lett →ₗ[ℂ] ℂ) (x : Alg) : annE (-a) x = -annE a x := LinearMap.congr_fun (map_neg annEL a) x
theorem annO_neg (a : Lett →ₗ[ℂ] ℂ) (x : Alg) : annO (-a) x = -annO a x := LinearMap.congr_fun (map_neg annOL a) x
theorem kE (n u c p) : rE (T n u (Pi.single c (p, 0))) = 0 := by rw [T_s, rE_s, mul_zero, map_zero, single0]
theorem kO (n u c p) : rO (T n u (Pi.single c (0, p))) = 0 := by rw [T_s, rO_s, mul_zero, map_zero, single0]
theorem qE (n u c q) : (ev (rE (T n u (Pi.single c (0, q)))) : Alg) = Fbar c (t0 n u * r0 q) := by rw [T_s, rE_s, map_mul, r0_tt]; rfl
theorem qO (n u c q) : (od (rO (T n u (Pi.single c (q, 0)))) : Alg) = lam c (t0 n u * r0 q) := by rw [T_s, rO_s, map_mul, r0_tt]; rfl

/-- `F(p) F̄(q)`: the curvature `F` contracts, `F̄` remains. -/
theorem term_ev (n u c p q) (x : Alg) (hx : red x = x) :
    red (ope n u (ev (Pi.single c (p, 0)) * ev (Pi.single c (0, q))) x) = -(Fbar c (t0 n u * r0 q) * annE (aF u c p) x) := by
  rw [ope_def, gen_ev (T n u) (T n u) iE iO hx _ _ _ _ (kE ..) (p12 ..), p11, annE_neg, mul_neg, qE]
/-- `λ(p) λ̄(q)`: `λ̄` contracts, `λ` remains. -/
theorem term_od (n u c p q) (x : Alg) (hx : red x = x) :
    red (ope n u (od (Pi.single c (p, 0)) * od (Pi.single c (0, q))) x) = -(lam c (t0 n u * r0 p) * annO (aL u c q) x) := by
  rw [ope_def, gen_od (T n u) (T n u) iE iO hx _ _ _ _ (kO ..) (p22 ..), p21, annO_neg, mul_neg, qO]
theorem termK (n u c p c₁ c₂ p₁ p₂) (x : Alg) (hx : red x = x) :
    red (ope n u (ev (Pi.single c (p, 0)) * (od (Pi.single c₁ (p₁, 0)) * od (Pi.single c₂ (p₂, 0)))) x) =
      -(lam c₁ (t0 n u * r0 p₁) * (lam c₂ (t0 n u * r0 p₂) * annE (aF u c p) x)) := by
  rw [ope_def, gen_K (T n u) (T n u) iE iO hx _ _ _ _ _ (kE ..) (p22 ..) (p22 ..), p11, annE_neg, mul_neg, mul_neg, qO, qO]

theorem Q_ev (α) (l : Lett) (x) : Q α (ev l * x) = ev l * Q α x + od (m₂ (μ α) l) * x := dd_ev _ _ l x
theorem Q_od (α) (l : Lett) (x) : Q α (od l * x) = -(od l * Q α x) + ev (m₁ (μ α) l) * x := dd_od _ _ l x
theorem Q_one (α) : Q α 1 = 0 := by simpa only [map_one] using (dd_one (m₂ (μ α)) (m₁ (μ α)) 1)
theorem Q_ev' (α) (l : Lett) : Q α (ev l) = od (m₂ (μ α) l) := by
  have := Q_ev α l 1; rwa [mul_one, mul_one, Q_one, mul_zero, zero_add] at this
theorem Q_od' (α) (l : Lett) : Q α (od l) = ev (m₁ (μ α) l) := by
  have := Q_od α l 1; rwa [mul_one, mul_one, Q_one, mul_zero, neg_zero, zero_add] at this
theorem m1s (p c a b) : m₁ p (Pi.single c (a, b)) = Pi.single c (p * a, 0) := cw_single _ _ _
theorem m2s (p c a b) : m₂ p (Pi.single c (a, b)) = Pi.single c (0, p * b) := cw_single _ _ _
theorem Q_lF (α c p q) : Q α (lam c p * Fbar c q) = ev (Pi.single c (μ α * p, 0)) * ev (Pi.single c (0, q)) - od (Pi.single c (p, 0)) * od (Pi.single c (0, μ α * q)) := by
  rw [lam, Fbar, Q_od, Q_ev', m1s, m2s]; abel
end Recon.FreeP
