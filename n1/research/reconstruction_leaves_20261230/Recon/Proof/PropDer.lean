import Recon.Stmt.Free
import Recon.Proof.ProductTools

/-!
# The node `PropDer`: `∂/∂y_α` of the propagator is the multiplication by `μ_α μ̄_-`

For a monomial of degree `k` in `μ` one compares the coefficients of `bt ^ k`, `s = |u|²`. The factors `(m_α + 1) (m_- + 1)` are derivatives of
`bt ^ (k + 1)` by `μ_α` and `μ̄_-`, and the statement becomes the identity `key`:
`σ bt = ε s + (∂_α bt) (∂_- bt)` with `ε`, `σ` the derivatives of `bt`, `s` by `y_α`.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- The derivatives by `y_α` of `|u|²` and of `bt u`. -/
def sig (α : Fin 2) (u : E4) : ℂ := ![-z u 1, z u 0] α
def eps (α : Fin 2) : Spin := ![-(μ 1 * μb 1), μ 0 * μb 1] α

theorem s_eq (u : E4) : (‖u‖ : ℂ) ^ 2 = z u 0 * y u 1 - z u 1 * y u 0 := by rw [← normSq_z, (y_eq u).1, (y_eq u).2]; ring

theorem dy_bt (α u) : Dy α u bt (eps α) := by
  have e (u : E4) : bt u = .C (y u 1) * (μ 0 * μb 1) + .C (y u 0) * -(μ 1 * μb 1) + .C (z u 1) * -(μ 0 * μb 0) + .C (z u 0) * (μ 1 * μb 0) := by
    rw [bt]; ring
  have hy (β) := (y_smooth β).differentiable (by simp) u
  have hz (β) := (z_smooth β).differentiable (by simp) u
  rw [show bt = _ from funext e]
  refine (Dy.add _ _ _ _ (.add _ _ _ _ (.add _ _ _ _ (.C (hy 1) _) (.C (hy 0) _)) (.C (hz 1) _)) (.C (hz 0) _)).cast ?_
  rw [dy_y, dy_y, dy_z, dy_z]
  fin_cases α <;> simp [eps]

theorem dy_s (α u) : DifferentiableAt ℝ (fun u : E4 => (‖u‖ : ℂ) ^ 2) u ∧ dy α (fun u : E4 => (‖u‖ : ℂ) ^ 2) u = sig α u := by
  refine ⟨normSq_smooth.differentiable (by simp) u, ?_⟩
  have hy (β) := (y_smooth β).differentiable (by simp) u
  have hz (β) := (z_smooth β).differentiable (by simp) u
  have e : (fun u : E4 => (‖u‖ : ℂ) ^ 2) = fun u => z u 0 * y u 1 + (-1) * (z u 1 * y u 0) := by funext u; rw [s_eq]; ring
  rw [e, dy_add ((hz 0).mul (hy 1)) ((differentiableAt_const _).mul ((hz 1).mul (hy 0))), dy_mul (differentiableAt_const _) ((hz 1).mul (hy 0)),
    dy_mul (hz 0) (hy 1), dy_mul (hz 1) (hy 0), dy_const, dy_z, dy_z, dy_y, dy_y]
  fin_cases α <;> simp [sig]

abbrev pd (i : Fin 2 ⊕ Fin 2) : Spin → Spin := MvPolynomial.pderiv i

theorem pd_bt (α u) : pd (.inr 0) (bt u) = -.C (z u 1) * μ 0 + .C (z u 0) * μ 1 ∧
    pd (.inl α) (bt u) = ![.C (y u 1) * μb 1 - .C (z u 1) * μb 0, .C (z u 0) * μb 0 - .C (y u 0) * μb 1] α ∧
    pd (.inl α) (pd (.inr 0) (bt u)) = .C (sig α u) := by
  have x (i j : Fin 2 ⊕ Fin 2) : pd i (MvPolynomial.X j) = if i = j then 1 else 0 := by
    rw [pd, MvPolynomial.pderiv_X, Pi.single_apply]; simp only [eq_comm]
  have h : pd (.inr 0) (bt u) = -.C (z u 1) * μ 0 + .C (z u 0) * μ 1 := by
    simp only [bt, map_add, map_sub, Derivation.leibniz, MvPolynomial.pderiv_C, x]; simp
  refine ⟨h, ?_, ?_⟩
  · fin_cases α <;> simp only [bt, map_add, map_sub, Derivation.leibniz, MvPolynomial.pderiv_C, x] <;> simp <;> ring
  · rw [h]
    fin_cases α <;> simp only [map_add, map_neg, neg_mul, Derivation.leibniz, MvPolynomial.pderiv_C, x] <;> simp [sig]

/-- The identity behind the node. -/
theorem key (α u) : .C (sig α u) * bt u = eps α * .C ((‖u‖ : ℂ) ^ 2) + pd (.inl α) (bt u) * pd (.inr 0) (bt u) := by
  rw [(pd_bt α u).1, (pd_bt α u).2.1, s_eq, bt]
  fin_cases α <;> simp [sig, eps] <;> ring

theorem pd_pow (α u) (k : ℕ) : pd (.inl α) (pd (.inr 0) (bt u ^ (k + 1))) =
    (k + 1 : Spin) * (k * bt u ^ (k - 1) * (pd (.inl α) (bt u) * pd (.inr 0) (bt u)) + bt u ^ k * .C (sig α u)) := by
  rw [← (pd_bt α u).2.2, pd, pd, Derivation.leibniz_pow, Nat.add_sub_cancel, map_nsmul, smul_eq_mul, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast; ring

/-- The coefficients of the derivative by `μ_α` and `μ̄_-`. -/
theorem coeff_pd (α : Fin 2) (p : Spin) (m : Fin 2 ⊕ Fin 2 →₀ ℕ) : (pd (.inl α) (pd (.inr 0) p)).coeff m =
    p.coeff (m + Finsupp.single (.inl α) 1 + Finsupp.single (.inr 0) 1) * ((m (.inl α) + 1) * (m (.inr 0) + 1)) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq, add_mul]
  | monomial m' r =>
    rw [pd, pd, MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : m' = m + Finsupp.single (.inl α) 1 + Finsupp.single (.inr 0) 1
    · subst h
      rw [if_pos (by ext i; simp [Finsupp.tsub_apply]), if_pos rfl]
      simp; ring
    · rw [if_neg h, zero_mul]
      split_ifs with h'
      · by_cases a : m' (.inr 0) = 0
        · simp [a]
        by_cases b : m' (.inl α) = 0
        · simp [b]
        refine absurd ?_ h
        rw [← h']; ext i
        by_cases i₀ : i = .inr 0
        · subst i₀; simp [Finsupp.tsub_apply]; omega
        by_cases i₁ : i = .inl α
        · subst i₁; simp [Finsupp.tsub_apply]; omega
        · simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm i₀, Ne.symm i₁]
      · rfl

theorem fact_shift (α : Fin 2) (m : Fin 2 ⊕ Fin 2 →₀ ℕ) :
    (∏ i, (((m + Finsupp.single (.inl α) 1 + Finsupp.single (.inr 0) 1 : Fin 2 ⊕ Fin 2 →₀ ℕ) i).factorial : ℂ)) =
      (∏ i, ((m i).factorial : ℂ)) * ((m (.inl α) + 1) * (m (.inr 0) + 1)) := by
  simp only [Fintype.prod_sum_type, Fin.prod_univ_two]
  fin_cases α <;> simp [Nat.factorial_succ] <;> ring

/-- **The node `PropDer`.** -/
theorem propDer : PropDer := fun α f u hu => by
  have s0 := normSq_ne hu
  refine (?_ : DifferentiableAt ℝ (fun u => FreeModel.prop u f) u ∧ _).2
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add]
    exact ⟨hp.1.add hq.1, by rw [dy_add hp.1 hq.1, hp.2, hq.2]⟩
  | monomial m r =>
    refine ⟨((prop_smooth _).contDiffAt (isOpen_compl_singleton.mem_nhds hu)).differentiableAt (by simp), ?_⟩
    have e : μ α * μb 0 * MvPolynomial.monomial m r = MvPolynomial.monomial (m + Finsupp.single (.inl α) 1 + Finsupp.single (.inr 0) 1) r := by
      rw [μ, μb, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul]
      exact congrArg (MvPolynomial.monomial · r) (by abel)
    have d : (m + Finsupp.single (.inl α) 1 + Finsupp.single (.inr 0) 1 : Fin 2 ⊕ Fin 2 →₀ ℕ) (.inl 0) +
        (m + Finsupp.single (.inl α) 1 + Finsupp.single (.inr 0) 1 : Fin 2 ⊕ Fin 2 →₀ ℕ) (.inl 1) = m (.inl 0) + m (.inl 1) + 1 := by
      fin_cases α <;> simp <;> ring
    rw [e, prop_monomial, d, fact_shift]
    have f0 (v : E4) (hv : v ≠ 0) := (prop_monomial v m r) |> fun h => h
    have F : DifferentiableAt ℝ (fun v => FreeModel.prop v (MvPolynomial.monomial m r)) u :=
      ((prop_smooth _).contDiffAt (isOpen_compl_singleton.mem_nhds hu)).differentiableAt (by simp)
    generalize m (.inl 0) + m (.inl 1) = k at f0 ⊢
    have c := coeff_pd α (bt u ^ (k + 1)) m
    have q := congrArg (MvPolynomial.coeff m) (congrArg (k * bt u ^ (k - 1) * ·) (key α u))
    obtain ⟨p, p'⟩ := (((dy_bt α u).pow k).map (MvPolynomial.lcoeff ℂ m)).dy
    obtain ⟨sd, sv⟩ := dy_s α u
    obtain ⟨w, w'⟩ := (((Dy.smul (α := α) _ (1 : ℂ) sd).cast (by rw [sv])).pow (k + 1)).dy
    simp only [smul_eq_mul, mul_one, Nat.add_sub_cancel] at w w'
    have h : dy α (fun v => FreeModel.prop v (MvPolynomial.monomial m r) * ((‖v‖ : ℂ) ^ 2) ^ (k + 1)) u =
        dy α (fun v => r * ((-1) ^ k * (∏ i, ((m i).factorial : ℂ)) / k.factorial) * MvPolynomial.lcoeff ℂ m (bt v ^ k)) u := by
      refine dy_congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hu] with v hv
      have := pow_ne_zero (k + 1) (normSq_ne hv)
      rw [f0 v hv, MvPolynomial.lcoeff_apply, mul_assoc, div_mul_cancel₀ _ this, mul_assoc]
    rw [dy_mul F w, dy_mul (differentiableAt_const _) p, dy_const, w', p', f0 u hu, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply,
      zero_mul, zero_add] at h
    have q' : k * sig α u * (bt u ^ k).coeff m = (‖u‖ : ℂ) ^ 2 * (k * bt u ^ (k - 1) * eps α : Spin).coeff m +
        (k * bt u ^ (k - 1) * (pd (.inl α) (bt u) * pd (.inr 0) (bt u)) : Spin).coeff m := by
      have e₁ : (k * bt u ^ (k - 1) * (.C (sig α u) * bt u) : Spin) = .C (k * sig α u) * bt u ^ k := by
        rcases k with _ | k
        · simp
        · rw [Nat.add_sub_cancel, pow_succ]; simp only [map_mul, map_natCast]; ring
      have e₂ : (k * bt u ^ (k - 1) * (eps α * .C ((‖u‖ : ℂ) ^ 2) + pd (.inl α) (bt u) * pd (.inr 0) (bt u)) : Spin) =
        .C ((‖u‖ : ℂ) ^ 2) * (k * bt u ^ (k - 1) * eps α) + k * bt u ^ (k - 1) * (pd (.inl α) (bt u) * pd (.inr 0) (bt u)) := by ring
      beta_reduce at q
      rw [e₁, e₂, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at q
      exact q
    have c' : (k + 1 : ℂ) * ((k * bt u ^ (k - 1) * (pd (.inl α) (bt u) * pd (.inr 0) (bt u)) : Spin).coeff m + sig α u * (bt u ^ k).coeff m) =
        (bt u ^ (k + 1)).coeff (m + Finsupp.single (.inl α) 1 + Finsupp.single (.inr 0) 1) * ((m (.inl α) + 1) * (m (.inr 0) + 1)) := by
      rw [← c, pd_pow, show (k + 1 : Spin) = .C (k + 1 : ℂ) by simp, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add, mul_comm (bt u ^ k),
        MvPolynomial.coeff_C_mul]
    have k0 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have kf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    rw [Nat.factorial_succ]
    push_cast at h ⊢
    generalize (‖u‖ : ℂ) ^ 2 = s at *
    generalize (∏ i, ((m i).factorial : ℂ)) = P at *
    generalize (bt u ^ k).coeff m = N at *
    generalize (k * bt u ^ (k - 1) * eps α : Spin).coeff m = a at *
    generalize (k * bt u ^ (k - 1) * (pd (.inl α) (bt u) * pd (.inr 0) (bt u)) : Spin).coeff m = b at *
    generalize (bt u ^ (k + 1)).coeff _ = c₁ at *
    generalize (m (.inl α) + 1 : ℂ) * (m (.inr 0) + 1) = M at *
    generalize dy α _ u = X at *
    have sk : s ^ (k + 1) ≠ 0 := pow_ne_zero _ s0
    refine mul_right_cancel₀ (mul_ne_zero sk s0) ?_
    have R : r * ((-1) ^ (k + 1) * (P * M) / ((k + 1) * k.factorial) * c₁ / s ^ (k + 1 + 1)) * (s ^ (k + 1) * s) =
        -(r * ((-1) ^ k * P / k.factorial)) * (b + sig α u * N) := by
      field_simp; linear_combination (r * (-1) ^ k * P * s ^ (k + 1) * s * k.factorial) * c'
    have L : r * ((-1) ^ k * P / k.factorial * N / s ^ (k + 1)) * ((k + 1) * s ^ k * sig α u) * s =
        r * ((-1) ^ k * P / k.factorial) * ((k + 1) * N * sig α u) := by
      field_simp; ring
    rw [R]
    linear_combination s * h - L - r * ((-1) ^ k * P / k.factorial) * q'

example : PropDer := propDer

end Recon.Free

#print axioms Recon.Free.propDer
