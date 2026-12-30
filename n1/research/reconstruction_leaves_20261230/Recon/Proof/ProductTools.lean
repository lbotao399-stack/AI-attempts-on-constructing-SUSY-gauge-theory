import Recon.Proof.FreeTools
import Recon.Proof.ShellTools

/-!
# Tools for the free product `ope`

* The recursion on the letters of the first factor: `ope_one`, `ope_ev`, `ope_od` and the same for the four types of letters (`ope_lam`, `ope_lamb`,
  `ope_Ff`, `ope_Fbar`). `tay n u` is the Taylor polynomial, `tl n u` the multiplication of a letter by it. `cE u l`, `cO u l` are the contractions
  with the commuting (anticommuting) letter `l`:
  derivations of `Alg` with numbers as values (`isDer_cE`, `isDer_cO`, `cE_ev`, `cO_od`, `cE_Ff_Fbar`, ...).
* The propagator: `prop_monomial`, `prop_of_ne` (it vanishes if the degrees in `μ` and `μ̄` differ), `coeff_r0`, `ct_apply`, `r0_tay`.
* `Sm F`: `F : E4 → M` is a finite sum of vectors with coefficients that are smooth away from `0`. `Dy α u F F'`: a finite sum with coefficients
  differentiable at `u`, and `F'` is its derivative `dy α`. Both pass through linear and bilinear maps.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-! ## Contractions -/

section Gen
variable {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

theorem isDer_annE (a : U →ₗ[ℂ] ℂ) : IsDer 1 (annE a : Module.End ℂ (Sup U W)) := isDer_der _
theorem isDer_annO (b : W →ₗ[ℂ] ℂ) : IsDer (-1) (annO b : Module.End ℂ (Sup U W)) := isDer_der _
@[simp] theorem annE_ev' (a : U →ₗ[ℂ] ℂ) (u) : annE a (ev u : Sup U W) = algebraMap ℂ _ (a u) := der_ev' _ _
@[simp] theorem annE_od' (a : U →ₗ[ℂ] ℂ) (w) : annE a (od w : Sup U W) = 0 := der_od' _ _
@[simp] theorem annO_ev' (b : W →ₗ[ℂ] ℂ) (u) : annO b (ev u : Sup U W) = 0 := der_ev' _ _
@[simp] theorem annO_od' (b : W →ₗ[ℂ] ℂ) (w) : annO b (od w : Sup U W) = algebraMap ℂ _ (b w) := der_od' _ _

/-- The second copy. -/
def snd2 : Sup U W →ₐ[ℂ] Sup (U × U) (W × W) := FreeModel.sub (.inr ℂ _ _) (.inr ℂ _ _)

theorem ann_snd2_E (a : U →ₗ[ℂ] ℂ) (x : Sup U W) : annE (a ∘ₗ .snd ℂ U U) (snd2 x) = snd2 (annE a x) := by
  have := (isDer_annE (W := W) a).comp_hom (isDer_annE (W := W × W) (a ∘ₗ .snd ℂ U U)) (φ := snd2) (sub_sg 1 _ _) 1
    (fun u => by simp [snd2, AlgHom.commutes]) (fun w => by simp [snd2]) x
  rw [this, one_smul]
theorem ann_snd2_O (b : W →ₗ[ℂ] ℂ) (x : Sup U W) : annO (b ∘ₗ .snd ℂ W W) (snd2 x) = snd2 (annO b x) := by
  have := (isDer_annO (U := U) b).comp_hom (isDer_annO (U := U × U) (b ∘ₗ .snd ℂ W W)) (φ := snd2) (sub_sg (-1) _ _) 1
    (fun u => by simp [snd2]) (fun w => by simp [snd2, AlgHom.commutes]) x
  rw [this, one_smul]

variable (a : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) (b : W →ₗ[ℂ] W →ₗ[ℂ] ℂ)

theorem wick_ev (u) (y : Sup (U × U) (W × W)) : wick a b (ev u) y = ev (u, 0) * y + annE (a u ∘ₗ .snd ℂ U U) y :=
  LinearMap.congr_fun (lift_ev _ u) y
theorem wick_od (w) (y : Sup (U × U) (W × W)) : wick a b (od w) y = od (w, 0) * y + annO (b w ∘ₗ .snd ℂ W W) y :=
  LinearMap.congr_fun (lift_od _ w) y

/-- Letters of the first copy pass through the contractions. -/
theorem wick_mul_ev (A : Sup U W) (u) : ∀ y, wick a b A (ev (u, 0) * y) = ev (u, 0) * wick a b A y := by
  refine ind (C := fun A => ∀ y, wick a b A (ev (u, 0) * y) = ev (u, 0) * wick a b A y) (fun r y => ?_) (fun v y => ?_) (fun w y => ?_)
    (fun x y hx hy z => ?_) (fun x y hx hy z => ?_) A <;> beta_reduce at *
  · rw [AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, mul_smul_comm]
  · rw [wick_ev, wick_ev, annE_ev, mul_add, ← mul_assoc, ← mul_assoc, ev_ev (v, 0)]; simp
  · rw [wick_od, wick_od, annO_ev, mul_add, ← mul_assoc, ← mul_assoc, ev_od]
  · rw [map_mul (wick a b), Module.End.mul_apply, Module.End.mul_apply, hy, hx]
  · rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy, mul_add]
theorem wick_mul_od (A : Sup U W) (w) : ∀ y, wick a b (sg (-1) A) (od (w, 0) * y) = od (w, 0) * wick a b A y := by
  refine ind (C := fun A => ∀ y, wick a b (sg (-1) A) (od (w, 0) * y) = od (w, 0) * wick a b A y) (fun r y => ?_) (fun v y => ?_) (fun w' y => ?_)
    (fun x y hx hy z => ?_) (fun x y hx hy z => ?_) A <;> beta_reduce at *
  · rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, mul_smul_comm]
  · rw [sg_ev, wick_ev, wick_ev, annE_od, mul_add, ← mul_assoc, ← mul_assoc, ev_od]
  · rw [sg_od, neg_one_smul, map_neg, LinearMap.neg_apply, wick_od, wick_od, annO_od, mul_add, ← mul_assoc, ← mul_assoc, od_od (w', 0)]
    simp [add_comm]
  · rw [map_mul (sg (-1)), map_mul (wick a b), map_mul (wick a b), Module.End.mul_apply, Module.End.mul_apply, hy, hx]
  · rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy, mul_add]

theorem ev_comm (u) (A : Sup U W) : ev u * A = A * ev u := by
  refine ind (C := fun A => ev u * A = A * ev u) (fun r => (Algebra.commutes r _).symm) (fun v => ev_ev _ _) (fun w => ev_od _ _)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) A <;> beta_reduce at *
  · rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  · rw [mul_add, add_mul, hx, hy]
theorem od_comm (w) (A : Sup U W) : od w * A = sg (-1) A * od w := by
  refine ind (C := fun A => od w * A = sg (-1) A * od w) (fun r => ?_) (fun v => ?_) (fun w' => ?_)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) A <;> beta_reduce at *
  · rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  · rw [sg_ev, ev_od]
  · rw [sg_od, neg_one_smul, neg_mul, od_od]
  · rw [← mul_assoc, hx, mul_assoc, hy, map_mul, mul_assoc]
  · rw [mul_add, map_add, add_mul, hx, hy]

theorem wick_ev_mul (u) (A V : Sup U W) : wick a b (ev u * A) (snd2 V) = ev (u, 0) * wick a b A (snd2 V) + wick a b A (snd2 (annE (a u) V)) := by
  rw [ev_comm, map_mul, Module.End.mul_apply, wick_ev, map_add, wick_mul_ev, ann_snd2_E]
theorem wick_od_mul (w) (A V : Sup U W) :
    wick a b (od w * A) (snd2 V) = od (w, 0) * wick a b A (snd2 V) + wick a b (sg (-1) A) (snd2 (annO (b w) V)) := by
  rw [od_comm, map_mul, Module.End.mul_apply, wick_od, map_add, wick_mul_od, ann_snd2_O]
end Gen

/-! ## The recursion for `ope` -/

/-- The Taylor polynomial of `ope`: the exponential of `Σ_α (z_α μ_α μ̄_+ + y_α μ_α μ̄_-)` up to the order `n`. -/
def tay (n : ℕ) (u : E4) : Spin :=
  ∑ k ∈ Finset.range (n + 1), MvPolynomial.C ((k.factorial : ℂ)⁻¹) * (∑ α, (.C (z u α) * μ α * μb 1 + .C (y u α) * μ α * μb 0)) ^ k
/-- The Taylor series of a letter. -/
def tl (n : ℕ) (u : E4) : Lett →ₗ[ℂ] Lett := cw (.prodMap (.mulLeft ℂ (tay n u)) (.mulLeft ℂ (tay n u)))
@[simp] theorem tl_apply (n u) (l : Lett) (c) : tl n u l c = (tay n u * (l c).1, tay n u * (l c).2) := rfl

/-- The contractions with a letter of the first factor. -/
def cE (u : E4) (l : Lett) : Module.End ℂ Alg := annE (-pair 1 u l)
def cO (u : E4) (l : Lett) : Module.End ℂ Alg := annO (pair (-1) u l)

section
variable (n : ℕ) (u : E4) (l l' : Lett) (A V : Alg)

/-- The two copies are identified after the Taylor expansion of the first. -/
def glue : Sup (Lett × Lett) (Lett × Lett) →ₐ[ℂ] Alg := FreeModel.sub ((tl n u).coprod .id) ((tl n u).coprod .id)
theorem ope_eq : ope n u A V = glue n u (wick (-pair 1 u) (pair (-1) u) A (snd2 V)) := rfl

theorem ope_c (r : ℂ) : ope n u (algebraMap ℂ _ r) V = r • V := by
  rw [ope_eq, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  exact congrArg _ (hom_ext (φ := (glue n u).comp snd2) (ψ := .id ℂ _) (by simp [glue, snd2]) (by simp [glue, snd2]) V)
@[simp] theorem ope_one : ope n u 1 V = V := by simpa using ope_c n u V 1

/-- **The recursion.** The first letter is not contracted, or it is contracted with a letter of `V`. -/
theorem ope_ev : ope n u (ev l * A) V = ev (tl n u l) * ope n u A V + ope n u A (cE u l V) := by
  rw [ope_eq, wick_ev_mul, map_add, map_mul]
  exact congrArg₂ (· + ·) (congrArg₂ (· * ·) ((sub_ev _ _ _).trans (by simp)) rfl) rfl
theorem ope_od : ope n u (od l * A) V = od (tl n u l) * ope n u A V + ope n u (par A) (cO u l V) := by
  rw [ope_eq, wick_od_mul, map_add, map_mul, par_eq]
  exact congrArg₂ (· + ·) (congrArg₂ (· * ·) ((sub_od _ _ _).trans (by simp)) rfl) rfl

/-! ### The contractions as derivations -/

theorem isDer_cE : IsDer 1 (cE u l) := isDer_annE _
theorem isDer_cO : IsDer (-1) (cO u l) := isDer_annO _
theorem cE_mul (x y : Alg) : cE u l (x * y) = x * cE u l y + cE u l x * y := by simpa using isDer_cE u l x y
theorem cO_mul (x y : Alg) : cO u l (x * y) = par x * cO u l y + cO u l x * y := by rw [par_eq]; exact isDer_cO u l x y
@[simp] theorem cE_ev : cE u l (ev l') = algebraMap ℂ _ (-pair 1 u l l') := annE_ev' _ _
@[simp] theorem cE_od : cE u l (od l') = 0 := annE_od' _ _
@[simp] theorem cO_ev : cO u l (ev l') = 0 := annO_ev' _ _
@[simp] theorem cO_od : cO u l (od l') = algebraMap ℂ _ (pair (-1) u l l') := annO_od' _ _
theorem cE_c (r : ℂ) : cE u l (algebraMap ℂ _ r) = 0 := (isDer_cE u l).c r
theorem cO_c (r : ℂ) : cO u l (algebraMap ℂ _ r) = 0 := (isDer_cO u l).c r
@[simp] theorem cE_one : cE u l 1 = 0 := (isDer_cE u l).one
@[simp] theorem cO_one : cO u l 1 = 0 := (isDer_cO u l).one

theorem pair_apply (ε : ℂ) : pair ε u l l' = ∑ c, prop u ((l c).1 * flip (l' c).2 + ε • ((l c).2 * flip (l' c).1)) := rfl
theorem pair_single (ε : ℂ) (c c' : Fin 3) (x y : Spin × Spin) : pair ε u (Pi.single c x) (Pi.single c' y) =
    if c = c' then prop u (x.1 * flip y.2) + ε * prop u (x.2 * flip y.1) else 0 := by
  rw [pair_apply, Finset.sum_eq_single c (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (fun h => absurd (Finset.mem_univ c) h), Pi.single_eq_same]
  split_ifs with h
  · subst h; rw [Pi.single_eq_same, map_add, map_smul, smul_eq_mul]
  · simp [Pi.single_eq_of_ne h]

variable (c c' : Fin 3) (p q : Spin)

/-- The letters `(p, 0)` and `(0, p)` of the colour `c`. -/
abbrev l₁ : Lett := Pi.single c (p, 0)
abbrev l₂ : Lett := Pi.single c (0, p)

theorem ct_apply : ct u p q = prop u (p * flip q) := rfl
@[simp] theorem cE_Ff_Ff : cE u (l₁ c p) (Ff c' q) = 0 := by simp [Ff, pair_single]
@[simp] theorem cE_Ff_Fbar : cE u (l₁ c p) (Fbar c' q) = algebraMap ℂ _ (if c = c' then -ct u p q else 0) := by
  rw [Fbar, cE_ev, pair_single]; split_ifs <;> simp [ct_apply]
@[simp] theorem cE_Fbar_Ff : cE u (l₂ c p) (Ff c' q) = algebraMap ℂ _ (if c = c' then -ct u p q else 0) := by
  rw [Ff, cE_ev, pair_single]; split_ifs <;> simp [ct_apply]
@[simp] theorem cE_Fbar_Fbar : cE u (l₂ c p) (Fbar c' q) = 0 := by simp [Fbar, pair_single]
@[simp] theorem cE_lam : cE u l (lam c' q) = 0 := cE_od _ _ _
@[simp] theorem cE_lamb : cE u l (lamb c' q) = 0 := cE_od _ _ _
@[simp] theorem cO_lam_lam : cO u (l₁ c p) (lam c' q) = 0 := by simp [lam, pair_single]
@[simp] theorem cO_lam_lamb : cO u (l₁ c p) (lamb c' q) = algebraMap ℂ _ (if c = c' then ct u p q else 0) := by
  rw [lamb, cO_od, pair_single]; split_ifs <;> simp [ct_apply]
@[simp] theorem cO_lamb_lam : cO u (l₂ c p) (lam c' q) = algebraMap ℂ _ (if c = c' then -ct u p q else 0) := by
  rw [lam, cO_od, pair_single]; split_ifs <;> simp [ct_apply]
@[simp] theorem cO_lamb_lamb : cO u (l₂ c p) (lamb c' q) = 0 := by simp [lamb, pair_single]
@[simp] theorem cO_Ff : cO u l (Ff c' q) = 0 := cO_ev _ _ _
@[simp] theorem cO_Fbar : cO u l (Fbar c' q) = 0 := cO_ev _ _ _

theorem tl_l₁ : tl n u (l₁ c p) = l₁ c (tay n u * p) := (cw_single _ _ _).trans (by simp)
theorem tl_l₂ : tl n u (l₂ c p) = l₂ c (tay n u * p) := (cw_single _ _ _).trans (by simp)

theorem ope_lam : ope n u (lam c p * A) V = lam c (tay n u * p) * ope n u A V + ope n u (par A) (cO u (l₁ c p) V) := by
  rw [lam, ope_od, tl_l₁, lam]
theorem ope_lamb : ope n u (lamb c p * A) V = lamb c (tay n u * p) * ope n u A V + ope n u (par A) (cO u (l₂ c p) V) := by
  rw [lamb, ope_od, tl_l₂, lamb]
theorem ope_Ff : ope n u (Ff c p * A) V = Ff c (tay n u * p) * ope n u A V + ope n u A (cE u (l₁ c p) V) := by
  rw [Ff, ope_ev, tl_l₁, Ff]
theorem ope_Fbar : ope n u (Fbar c p * A) V = Fbar c (tay n u * p) * ope n u A V + ope n u A (cE u (l₂ c p) V) := by
  rw [Fbar, ope_ev, tl_l₂, Fbar]
end

/-! ## The propagator -/

/-- `Σ μ_α μ̄_α̇ ∂_{αα̇} s`. -/
def bt (u : E4) : Spin := .C (y u 1) * μ 0 * μb 1 - .C (y u 0) * μ 1 * μb 1 - .C (z u 1) * μ 0 * μb 0 + .C (z u 0) * μ 1 * μb 0

theorem prop_monomial (u : E4) (m : Fin 2 ⊕ Fin 2 →₀ ℕ) (r : ℂ) : prop u (MvPolynomial.monomial m r) =
    r * ((-1) ^ (m (.inl 0) + m (.inl 1)) * (∏ i, ((m i).factorial : ℂ)) / (m (.inl 0) + m (.inl 1)).factorial *
      (bt u ^ (m (.inl 0) + m (.inl 1))).coeff m / ((‖u‖ : ℂ) ^ 2) ^ (m (.inl 0) + m (.inl 1) + 1)) := by
  have e : MvPolynomial.monomial m r = r • MvPolynomial.basisMonomials (Fin 2 ⊕ Fin 2) ℂ m := by simp [MvPolynomial.smul_monomial]
  rw [e, map_smul, FreeModel.prop, Basis.constr_basis]; rfl

/-- The coefficient at a monomial without `μ̄_-`. -/
theorem coeff_r0 (p : Spin) (m : Fin 2 ⊕ Fin 2 →₀ ℕ) (h : m (.inr 0) = 0) : (r0 p).coeff m = p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | monomial m' r =>
    rw [r0_monomial]
    split_ifs with h'
    · rfl
    · rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial, if_neg]; rintro rfl; exact h' h
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

theorem r0_bt (u : E4) : r0 (bt u) = (.C (y u 1) * μ 0 - .C (y u 0) * μ 1) * μb 1 := by
  simp only [bt, map_add, map_sub, map_mul, r0_μ, r0_μb0, r0_μb1, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; ring
theorem r0_tay (n : ℕ) (u : E4) : r0 (tay n u) = t0 n u := by
  simp only [tay, t0, map_sum, map_add, map_mul, map_pow, r0_μ, r0_μb0, r0_μb1, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    Fin.sum_univ_two, mul_zero, add_zero]

/-- `μ ↦ xμ`, `μ̄ ↦ x⁻¹μ̄`. -/
def tw (x : ℂ) : Spin →ₐ[ℂ] Spin := MvPolynomial.aeval (Sum.elim (fun α => x • μ α) fun α => x⁻¹ • μb α)
theorem tw_monomial (x : ℂ) (m : Fin 2 ⊕ Fin 2 →₀ ℕ) (r : ℂ) : tw x (MvPolynomial.monomial m r) =
    (x ^ (m (.inl 0) + m (.inl 1)) * x⁻¹ ^ (m (.inr 0) + m (.inr 1))) • MvPolynomial.monomial m r := by
  rw [tw, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, smul_pow, MvPolynomial.algebraMap_eq,
    MvPolynomial.smul_eq_C_mul, map_mul, map_pow, pow_add]
  ring
theorem coeff_tw (x : ℂ) (p : Spin) (m : Fin 2 ⊕ Fin 2 →₀ ℕ) :
    (tw x p).coeff m = x ^ (m (.inl 0) + m (.inl 1)) * x⁻¹ ^ (m (.inr 0) + m (.inr 1)) * p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | monomial m' r =>
    rw [tw_monomial, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]
theorem tw_bt {x : ℂ} (hx : x ≠ 0) (u : E4) : tw x (bt u) = bt u := by
  have e : (MvPolynomial.C x : Spin) * MvPolynomial.C x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h (α) : tw x (μ α) = .C x * μ α := by simp [tw, MvPolynomial.smul_eq_C_mul]
  have h' (α) : tw x (μb α) = .C x⁻¹ * μb α := by simp [tw, MvPolynomial.smul_eq_C_mul]
  simp only [bt, map_add, map_sub, map_mul, h, h', ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  simp only [MvPolynomial.algebraMap_eq]
  linear_combination (.C (y u 1) * μ 0 * μb 1 - .C (y u 0) * μ 1 * μb 1 - .C (z u 1) * μ 0 * μb 0 + .C (z u 0) * μ 1 * μb 0 : Spin) * e

/-- The propagator vanishes if the degrees in `μ` and `μ̄` differ. -/
theorem prop_of_ne (u : E4) (m : Fin 2 ⊕ Fin 2 →₀ ℕ) (r : ℂ) (h : m (.inl 0) + m (.inl 1) ≠ m (.inr 0) + m (.inr 1)) :
    prop u (MvPolynomial.monomial m r) = 0 := by
  have e : (bt u ^ (m (.inl 0) + m (.inl 1))).coeff m = 0 := by
    have := coeff_tw 2 (bt u ^ (m (.inl 0) + m (.inl 1))) m
    rw [map_pow, tw_bt two_ne_zero] at this
    by_contra hn
    have e : (2 : ℂ) ^ (m (.inl 0) + m (.inl 1)) = 2 ^ (m (.inr 0) + m (.inr 1)) := by
      have h1 := mul_right_cancel₀ hn ((one_mul _).trans this)
      rw [inv_pow] at h1; field_simp at h1; exact h1.symm
    exact h (Nat.pow_right_injective le_rfl (by exact_mod_cast e))
  rw [prop_monomial, e]; simp

/-! ## Functions with values in a module -/

section
variable {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

/-- A finite sum of vectors with coefficients that are smooth away from `0`. -/
inductive Sm : (E4 → M) → Prop
  | smul (f : E4 → ℂ) (x : M) : ContDiffOn ℝ (⊤ : ℕ∞) f {0}ᶜ → Sm fun u => f u • x
  | add (F G : E4 → M) : Sm F → Sm G → Sm fun u => F u + G u

theorem Sm.const (x : M) : Sm fun _ => x := by simpa using Sm.smul (fun _ => 1) x contDiffOn_const
theorem Sm.sum {ι : Type*} (s : Finset ι) (F : ι → E4 → M) (h : ∀ i ∈ s, Sm (F i)) : Sm fun u => ∑ i ∈ s, F i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sm.const (0 : M)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add _ _ (h _ (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem Sm.fsmul {F : E4 → M} (h : Sm F) {f : E4 → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f {0}ᶜ) : Sm fun u => f u • F u := by
  induction h with
  | smul g x hg => simp only [smul_smul]; exact .smul _ x (hf.mul hg)
  | add F G _ _ a b => simp only [smul_add]; exact .add _ _ a b
theorem Sm.map {F : E4 → M} (h : Sm F) (T : M →ₗ[ℂ] N) : Sm fun u => T (F u) := by
  induction h with
  | smul g x hg => simp only [map_smul]; exact .smul _ _ hg
  | add F G _ _ a b => simp only [map_add]; exact .add _ _ a b
/-- A linear map that depends on the point. -/
theorem Sm.app {F : E4 → M} (h : Sm F) {T : E4 → M →ₗ[ℂ] N} (hT : ∀ x, Sm fun u => T u x) : Sm fun u => T u (F u) := by
  induction h with
  | smul g x hg => simp only [map_smul]; exact (hT x).fsmul hg
  | add F G _ _ a b => simp only [map_add]; exact .add _ _ a b
theorem Sm.bil {F : E4 → M} {G : E4 → N} (h : Sm F) (h' : Sm G) (T : M →ₗ[ℂ] N →ₗ[ℂ] P) : Sm fun u => T (F u) (G u) :=
  h'.app (T := fun u => T (F u)) fun x => h.map (T.flip x)
theorem Sm.smooth {f : E4 → ℂ} (h : Sm f) : ContDiffOn ℝ (⊤ : ℕ∞) f {0}ᶜ := by
  induction h with
  | smul g x hg => exact hg.mul contDiffOn_const
  | add F G _ _ a b => exact a.add b

/-- A finite sum of vectors with coefficients differentiable at `u`, and its derivative `dy α`. -/
inductive Dy (α : Fin 2) (u : E4) : (E4 → M) → M → Prop
  | smul (f : E4 → ℂ) (x : M) : DifferentiableAt ℝ f u → Dy α u (fun v => f v • x) (dy α f u • x)
  | add (F G : E4 → M) (F' G' : M) : Dy α u F F' → Dy α u G G' → Dy α u (fun v => F v + G v) (F' + G')

variable {α : Fin 2} {u : E4}
theorem Dy.const (x : M) : Dy α u (fun _ => x) 0 := by simpa [dy_const] using Dy.smul (α := α) (u := u) (fun _ => 1) x (differentiableAt_const _)
theorem Dy.cast {F : E4 → M} {F' F'' : M} (h : Dy α u F F') (e : F' = F'') : Dy α u F F'' := e ▸ h
theorem Dy.sum {ι : Type*} (s : Finset ι) (F : ι → E4 → M) (F' : ι → M) (h : ∀ i ∈ s, Dy α u (F i) (F' i)) :
    Dy α u (fun v => ∑ i ∈ s, F i v) (∑ i ∈ s, F' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dy.const (0 : M)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add _ _ _ _ (h _ (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem Dy.fsmul {F : E4 → M} {F' : M} (h : Dy α u F F') {f : E4 → ℂ} (hf : DifferentiableAt ℝ f u) :
    Dy α u (fun v => f v • F v) (dy α f u • F u + f u • F') := by
  induction h with
  | smul g x hg =>
    simp only [smul_smul, ← add_smul]
    exact (Dy.smul (fun v => f v * g v) x (hf.mul hg)).cast (by rw [dy_mul hf hg])
  | add F G F' G' _ _ a b => simp only [smul_add]; exact (Dy.add _ _ _ _ a b).cast (by abel)
theorem Dy.map {F : E4 → M} {F' : M} (h : Dy α u F F') (T : M →ₗ[ℂ] N) : Dy α u (fun v => T (F v)) (T F') := by
  induction h with
  | smul g x hg => simp only [map_smul]; exact .smul _ _ hg
  | add F G F' G' _ _ a b => simp only [map_add]; exact .add _ _ _ _ a b
/-- A linear map that depends on the point, with the derivative `T'`. -/
theorem Dy.app {F : E4 → M} {F' : M} (h : Dy α u F F') {T : E4 → M →ₗ[ℂ] N} {T' : M →ₗ[ℂ] N} (hT : ∀ x, Dy α u (fun v => T v x) (T' x)) :
    Dy α u (fun v => T v (F v)) (T' (F u) + T u F') := by
  induction h with
  | smul g x hg => simp only [map_smul]; exact ((hT x).fsmul hg).cast (by abel)
  | add F G F' G' _ _ a b => simp only [map_add]; exact (Dy.add _ _ _ _ a b).cast (by abel)
theorem Dy.bil {F : E4 → M} {G : E4 → N} {F' G'} (h : Dy α u F F') (h' : Dy α u G G') (T : M →ₗ[ℂ] N →ₗ[ℂ] P) :
    Dy α u (fun v => T (F v) (G v)) (T F' (G u) + T (F u) G') :=
  h'.app (T := fun v => T (F v)) fun x => h.map (T.flip x)
theorem Dy.dy {f : E4 → ℂ} {f' : ℂ} (h : Dy α u f f') : DifferentiableAt ℝ f u ∧ Free.dy α f u = f' := by
  induction h with
  | smul g x hg =>
    refine ⟨hg.mul (differentiableAt_const _), ?_⟩
    simp only [smul_eq_mul]
    rw [dy_mul hg (differentiableAt_const _), dy_const, mul_zero, add_zero]
  | add F G F' G' _ _ a b => exact ⟨a.1.add b.1, by rw [dy_add a.1 b.1, a.2, b.2]⟩
/-- A smooth sum is differentiable. -/
theorem Sm.dy {F : E4 → M} (h : Sm F) (hu : u ≠ 0) : ∃ F', Dy α u F F' := by
  induction h with
  | smul g x hg => exact ⟨_, .smul g x ((hg.contDiffAt (isOpen_compl_singleton.mem_nhds hu)).differentiableAt (by simp))⟩
  | add F G _ _ a b => obtain ⟨F', a⟩ := a; obtain ⟨G', b⟩ := b; exact ⟨_, .add _ _ _ _ a b⟩
end

section
variable {R : Type*} [Ring R] [Algebra ℂ R] {α : Fin 2} {u : E4}
theorem Sm.mul {F G : E4 → R} (h : Sm F) (h' : Sm G) : Sm fun u => F u * G u := h.bil h' (LinearMap.mul ℂ R)
theorem Sm.pow {F : E4 → R} (h : Sm F) (n : ℕ) : Sm fun u => F u ^ n := by
  induction n with
  | zero => simpa using Sm.const (1 : R)
  | succ n ih => simp only [pow_succ]; exact ih.mul h
theorem Dy.mul {F G : E4 → R} {F' G'} (h : Dy α u F F') (h' : Dy α u G G') : Dy α u (fun v => F v * G v) (F' * G u + F u * G') :=
  h.bil h' (LinearMap.mul ℂ R)
end
theorem Dy.pow {R : Type*} [CommRing R] [Algebra ℂ R] {α : Fin 2} {u : E4} {F : E4 → R} {F'} (h : Dy α u F F') (n : ℕ) :
    Dy α u (fun v => F v ^ n) (n * F u ^ (n - 1) * F') := by
  induction n with
  | zero => simpa using Dy.const (1 : R)
  | succ n ih =>
    simp only [pow_succ]
    refine (ih.mul h).cast ?_
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

/-! ## The coefficients are smooth -/

theorem y_eq (u : E4) : y u 0 = -starRingEnd ℂ (z u 1) ∧ y u 1 = starRingEnd ℂ (z u 0) := ⟨rfl, rfl⟩
theorem y_smooth (β : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) fun u => y u β := by
  fin_cases β
  · exact (conj_smooth 1).neg
  · exact conj_smooth 0
/-- `dy α` is the derivative by `y_α`. -/
theorem dy_y (α β u) : dy α (fun u => y u β) u = if α = β then 1 else 0 := by
  fin_cases β
  · have : (fun u => y u 0) = fun u => (-1 : ℂ) * starRingEnd ℂ (z u 1) := by funext u; simp [y_eq]
    refine (congrArg (dy α · u) this).trans ?_
    rw [dy_mul (differentiableAt_const _) ((conj_smooth 1).differentiable (by simp) u), dy_const, dy_conj]
    fin_cases α <;> simp
  · refine (dy_conj α 0 u).trans ?_
    fin_cases α <;> simp

theorem Sm.C {f : E4 → ℂ} (h : ContDiffOn ℝ (⊤ : ℕ∞) f {0}ᶜ) (p : Spin) : Sm fun u => MvPolynomial.C (f u) * p := by
  simpa only [MvPolynomial.smul_eq_C_mul] using Sm.smul f p h
theorem Dy.C {α u} {f : E4 → ℂ} (h : DifferentiableAt ℝ f u) (p : Spin) :
    Dy α u (fun u => MvPolynomial.C (f u) * p) (MvPolynomial.C (Free.dy α f u) * p) := by
  simpa only [MvPolynomial.smul_eq_C_mul] using Dy.smul f p h

theorem sm_tay (n : ℕ) : Sm (tay n) := by
  refine Sm.sum _ _ fun k _ => (Sm.const _).mul (Sm.pow (Sm.sum _ _ fun α _ => ?_) k)
  simp only [mul_assoc]
  exact .add _ _ (.C (z_smooth α).contDiffOn _) (.C (y_smooth α).contDiffOn _)
theorem sm_bt : Sm bt := by
  have e (u : E4) : bt u = .C (y u 1) * (μ 0 * μb 1) + .C (-y u 0) * (μ 1 * μb 1) + .C (-z u 1) * (μ 0 * μb 0) + .C (z u 0) * (μ 1 * μb 0) := by
    simp only [bt, map_neg]; ring
  rw [show bt = _ from funext e]
  exact .add _ _ (.add _ _ (.add _ _ (.C (y_smooth 1).contDiffOn _) (.C (y_smooth 0).neg.contDiffOn _)) (.C (z_smooth 1).neg.contDiffOn _))
    (.C (z_smooth 0).contDiffOn _)

theorem normSq_smooth : ContDiff ℝ (⊤ : ℕ∞) fun u : E4 => (‖u‖ : ℂ) ^ 2 := by
  simp only [← normSq_z]
  exact ((z_smooth 0).mul (conj_smooth 0)).add ((z_smooth 1).mul (conj_smooth 1))
theorem normSq_ne {u : E4} (h : u ≠ 0) : (‖u‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))

/-- The propagator is smooth away from `0`. -/
theorem prop_smooth (f : Spin) : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => prop u f) {0}ᶜ := by
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    simp only [prop_monomial, div_eq_mul_inv _ (((‖_‖ : ℂ) ^ 2) ^ _)]
    exact contDiffOn_const.mul ((contDiffOn_const.mul ((sm_bt.pow _).map (MvPolynomial.lcoeff ℂ m)).smooth).mul
      ((normSq_smooth.pow _).contDiffOn.inv fun u hu => pow_ne_zero _ (normSq_ne hu)))
  | add p q hp hq => simp only [map_add]; exact hp.add hq
theorem pair_smooth' (ε : ℂ) (l l' : Lett) : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => pair ε u l l') {0}ᶜ := by
  simp only [pair_apply]
  exact ContDiffOn.sum fun c _ => prop_smooth _

end Recon.Free
