import WardLib.FrameRot
import WardLib.Pole
import WardDag.AngularFinite
import WardDag.UnitaryDense
import WardDag.AngularFrame

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT
namespace WardProof.AngularFrame
open Theory

/-! ## Polynomial functions -/

/-- `f` is a polynomial function of the variables. -/
def Pol {ι : Type} (f : (ι → ℂ) → ℂ) : Prop := ∃ p : MvPolynomial ι ℂ, ∀ x, f x = p.eval x

section Pol
variable {ι κ : Type} {f g : (ι → ℂ) → ℂ}
theorem Pol.const (c : ℂ) : Pol fun _ : ι → ℂ => c := ⟨.C c, fun x => by simp⟩
theorem Pol.var (i : ι) : Pol fun x : ι → ℂ => x i := ⟨.X i, fun x => by simp⟩
theorem Pol.add (hf : Pol f) (hg : Pol g) : Pol fun x => f x + g x := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p + q, fun x => by simp [hp, hq]⟩
theorem Pol.mul (hf : Pol f) (hg : Pol g) : Pol fun x => f x * g x := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p * q, fun x => by simp [hp, hq]⟩
theorem Pol.neg (hf : Pol f) : Pol fun x => -f x := by
  obtain ⟨p, hp⟩ := hf; exact ⟨-p, fun x => by simp [hp]⟩
theorem Pol.sub (hf : Pol f) (hg : Pol g) : Pol fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
theorem Pol.sum {α} (t : Finset α) {f : α → (ι → ℂ) → ℂ} (h : ∀ i, Pol (f i)) :
    Pol fun x => ∑ i ∈ t, f i x := by
  choose p hp using h
  exact ⟨∑ i ∈ t, p i, fun x => by simp [hp]⟩
theorem Pol.comp {f : (κ → ℂ) → ℂ} (hf : Pol f) {u : (ι → ℂ) → κ → ℂ} (h : ∀ k, Pol fun x => u x k) :
    Pol fun x => f (u x) := by
  obtain ⟨p, hp⟩ := hf
  choose q hq using h
  refine ⟨MvPolynomial.bind₁ q p, fun x => ?_⟩
  beta_reduce
  rw [hp, ← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe,
    MvPolynomial.aeval_bind₁]
  congr 2
  funext k
  have := hq k x
  beta_reduce at this
  rw [this, ← MvPolynomial.coe_aeval_eq_eval]; rfl
end Pol

/-- A polynomial in `z, z⁻¹` that vanishes on the unit circle vanishes. -/
theorem circle_dense {f : (Bool → ℂ) → ℂ} (hf : Pol f)
    (h : ∀ z : ℂ, ‖z‖ = 1 → f (fun b => if b then z else z⁻¹) = 0) (z : ℂ) (hz : z ≠ 0) :
    f (fun b => if b then z else z⁻¹) = 0 := by
  obtain ⟨p, hp⟩ := hf
  have key : ∃ (N : ℕ) (P : Polynomial ℂ), ∀ z : ℂ, z ≠ 0 →
      z ^ N * p.eval (fun b => if b then z else z⁻¹) = P.eval z := by
    clear hp h
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨0, .C c, fun z _ => by simp⟩
    | add p q hp hq =>
      obtain ⟨N, P, a⟩ := hp; obtain ⟨M, Q, b⟩ := hq
      refine ⟨N + M, .X ^ M * P + .X ^ N * Q, fun z hz => ?_⟩
      simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        ← a z hz, ← b z hz]
      ring
    | mul_X p i hp =>
      obtain ⟨N, P, a⟩ := hp
      cases i with
      | true =>
        refine ⟨N, P * .X, fun z hz => ?_⟩
        simp only [map_mul, Polynomial.eval_mul, Polynomial.eval_X, ← a z hz, MvPolynomial.eval_X, if_true]
        ring
      | false =>
        refine ⟨N + 1, P, fun z hz => ?_⟩
        simp only [map_mul, ← a z hz, MvPolynomial.eval_X, Bool.false_eq_true, if_false]
        field_simp
        ring
  obtain ⟨N, P, hP⟩ := key
  have P0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P (Set.Infinite.mono (s := Metric.sphere (0 : ℂ) 1) ?_ ?_)
    · intro z hz
      have n : ‖z‖ = 1 := by simpa using hz
      have z0 : z ≠ 0 := fun e => by simp [e] at n
      change P.eval z = 0
      rw [← hP z z0, ← hp, h z n, mul_zero]
    · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (Complex.exp ((1 / (n + 1) : ℝ) * I))) ?_ ?_
      · intro n m e
        simp only at e
        have b (k : ℕ) : (1 / (k + 1) : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := by
          have : (0 : ℝ) < 1 / (k + 1) := by positivity
          have : (1 / (k + 1) : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
          constructor <;> linarith [Real.pi_gt_three]
        have a := congrArg Complex.arg e
        rw [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I, (toIocMod_eq_self _).mpr, (toIocMod_eq_self _).mpr] at a
        · have := (one_div_one_div ((n : ℝ) + 1)).symm.trans ((congrArg (1 / ·) a).trans (one_div_one_div _))
          exact_mod_cast add_right_cancel this
        · convert b m using 2; ring
        · convert b n using 2; ring
      · intro n; rw [mem_sphere_zero_iff_norm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [hp]
  have := hP z hz
  rw [P0, Polynomial.eval_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hz)

/-! ## Vectors and matrices -/

/-- the vector of a matrix, inverse to `eucC` -/
def co (M : M2) : Fin 4 → ℂ :=
  ![(M 0 0 + M 1 1) / 2, I / 2 * (M 0 1 + M 1 0), (M 1 0 - M 0 1) / 2, I / 2 * (M 0 0 - M 1 1)]

theorem eucC_val (w : Fin 4 → ℂ) : eucC w = !![w 0 - I * w 3, -(I * w 1) - w 2; -(I * w 1) + w 2, w 0 + I * w 3] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eucC, tm, pauli, Fin.sum_univ_four] <;> ring

theorem eucC_co (M : M2) : eucC (co M) = M := by
  rw [eucC_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [co]
  · linear_combination (-(M 0 0 - M 1 1) / 2) * I_sq
  · linear_combination (-(M 0 1 + M 1 0) / 2) * I_sq
  · linear_combination (-(M 0 1 + M 1 0) / 2) * I_sq
  · linear_combination ((M 0 0 - M 1 1) / 2) * I_sq

theorem co_eucC (w : Fin 4 → ℂ) : co (eucC w) = w := by
  rw [eucC_val]
  funext μ
  fin_cases μ <;> simp [co]
  · linear_combination -w 1 * I_sq
  · linear_combination -w 3 * I_sq

theorem det_eucC (w : Fin 4 → ℂ) : (eucC w).det = ∑ μ, w μ ^ 2 := by
  rw [eucC_val, det_fin_two_of, Fin.sum_univ_four]
  linear_combination -(w 1 ^ 2 + w 3 ^ 2) * I_sq

theorem eucC_real (w : E4) : eucC (fun μ => (w μ : ℂ)) = euc w := rfl

/-- A special unitary matrix is a real unit vector. -/
theorem real_of (C : SL2) (hC : C.1 ∈ unitary M2) : ∃ w : E4, ‖w‖ = 1 ∧ euc w = C.1 := by
  have e : star C.1 = !![C.1 1 1, -C.1 0 1; -C.1 1 0, C.1 0 0] := by
    have a : (C⁻¹).1 * C.1 = 1 := congrArg Subtype.val (inv_mul_cancel C)
    rw [← Matrix.adjugate_fin_two, ← Matrix.SpecialLinearGroup.coe_inv]
    change star C.1 = (C⁻¹).1
    calc star C.1 = (C⁻¹).1 * C.1 * star C.1 := by rw [a, one_mul]
      _ = (C⁻¹).1 := by rw [mul_assoc, unitary.mul_star_self_of_mem hC, mul_one]
  have e0 := congrFun (congrFun e 0) 0
  have e1 := congrFun (congrFun e 1) 0
  simp only [star_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, RCLike.star_def] at e0 e1
  let w : E4 := !₂[(C.1 0 0).re, -(C.1 0 1).im, -(C.1 0 1).re, -(C.1 0 0).im]
  have hw : euc w = C.1 := by
    rw [Pole.euc_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w, Complex.ext_iff]
    · have := e1; rw [Complex.ext_iff] at this; simp at this
      constructor <;> linarith [this.1, this.2]
    · have := e0; rw [Complex.ext_iff] at this; simp at this
      constructor <;> linarith [this.1, this.2]
  refine ⟨w, ?_, hw⟩
  have d : (eucC fun μ => (w μ : ℂ)).det = 1 := by rw [eucC_real, hw]; exact C.2
  rw [det_eucC] at d
  have d' : ∑ μ, w μ ^ 2 = 1 := by exact_mod_cast d
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simpa only [Real.norm_eq_abs, sq_abs] using d'

/-! ## The space of polynomial maps, and its equivariant part -/

theorem eucC_add (v w : Fin 4 → ℂ) : eucC (v + w) = eucC v + eucC w := by
  simp only [eucC, Pi.add_apply, add_smul, Finset.sum_add_distrib]
theorem eucC_smul (c : ℂ) (w : Fin 4 → ℂ) : eucC (c • w) = c • eucC w := by
  simp only [eucC, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- the motion of a complex vector -/
def tr (A B : M2) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun w := co (A * eucC w * Bᵀ)
  map_add' v w := by
    rw [eucC_add, mul_add, add_mul]
    funext μ; fin_cases μ <;> simp [co] <;> ring
  map_smul' c w := by
    rw [eucC_smul, mul_smul_comm, smul_mul_assoc]
    funext μ; fin_cases μ <;> simp [co] <;> ring

variable {T : Theory} {J : Type} [Fintype J]

/-- The map with coefficients `c`, polynomial in `w` and linear in `η`. -/
def Phi (p : J → MvPolynomial (Fin 4) ℂ) (c : J × Fin 4 × Fin 2 × Fin 2 → T.L) (w : Fin 4 → ℂ) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → Fin 2 → T.L) where
  toFun η β β' := ∑ j, ∑ ν, ((p j).eval w * η ν) • c (j, ν, β, β')
  map_add' η η' := by
    funext β β'; simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' t η := by
    funext β β'
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ν _ => by congr 1; ring

theorem Phi_apply (p : J → MvPolynomial (Fin 4) ℂ) (c : J × Fin 4 × Fin 2 × Fin 2 → T.L) (w η β β') :
    Phi p c w η β β' = ∑ j, ∑ ν, ((p j).eval w * η ν) • c (j, ν, β, β') := rfl

theorem Phi_single (p : J → MvPolynomial (Fin 4) ℂ) (c : J × Fin 4 × Fin 2 × Fin 2 → T.L) (w ν β β') :
    Phi p c w (Pi.single ν 1) β β' = ∑ j, (p j).eval w • c (j, ν, β, β') := by
  rw [Phi_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single ν] <;> simp +contextual [Pi.single_apply]

/-- equivariance for unitary pairs and real unit directions -/
def Eqv (p : J → MvPolynomial (Fin 4) ℂ) (c : J × Fin 4 × Fin 2 × Fin 2 → T.L) : Prop :=
  ∀ (z : ℂ) (A B : SL2), A.1 = !![z, 0; 0, z⁻¹] → A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ w w' η η' : E4,
    ‖w‖ = 1 → ‖w'‖ = 1 → euc w' = A.1 * euc w * B.1ᵀ → euc η' = A.1 * euc η * B.1ᵀ → ∀ β β',
    T.rot (A, B) (Phi p c (fun μ => (w μ : ℂ)) (fun μ => (η μ : ℂ)) β β') =
      (z ^ 2 * (A⁻¹).1 β β) • ∑ γ, (B⁻¹).1 β' γ • Phi p c (fun μ => (w' μ : ℂ)) (fun μ => (η' μ : ℂ)) β γ

section matrices
variable {ι : Type}
def PolM (M : (ι → ℂ) → M2) : Prop := ∀ i j, Pol fun x => M x i j
theorem PolM.mul {M N : (ι → ℂ) → M2} (hM : PolM M) (hN : PolM N) : PolM fun x => M x * N x := fun i j => by
  simp only [Matrix.mul_apply]
  exact Pol.sum _ fun k => (hM i k).mul (hN k j)
theorem PolM.tr {M : (ι → ℂ) → M2} (hM : PolM M) : PolM fun x => (M x)ᵀ := fun i j => hM j i
theorem PolM.co {M : (ι → ℂ) → M2} (hM : PolM M) (μ) : Pol fun x => co (M x) μ := by
  fin_cases μ <;> simp only [AngularFrame.co, div_eq_mul_inv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val]
  · exact ((hM 0 0).add (hM 1 1)).mul (.const _)
  · exact (Pol.const _).mul ((hM 0 1).add (hM 1 0))
  · exact ((hM 1 0).sub (hM 0 1)).mul (.const _)
  · exact (Pol.const _).mul ((hM 0 0).sub (hM 1 1))
end matrices

/-- **Density**: equivariance extends to all complex pairs and directions. -/
theorem Eqv.extend (hU : Ward.UnitaryDense) (hT : Core T) {p : J → MvPolynomial (Fin 4) ℂ}
    {c : J × Fin 4 × Fin 2 × Fin 2 → T.L} (h : Eqv p c) (z : ℂ) (A B : SL2) (hA : A.1 = !![z, 0; 0, z⁻¹])
    (w η w' η' : Fin 4 → ℂ) (hw : ∑ μ, w μ ^ 2 = 1) (e : eucC w' = A.1 * eucC w * B.1ᵀ)
    (e' : eucC η' = A.1 * eucC η * B.1ᵀ) (β β') :
    T.rot (A, B) (Phi p c w η β β') =
      (z ^ 2 * (A⁻¹).1 β β) • ∑ γ, (B⁻¹).1 β' γ • Phi p c w' η' β γ := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  let C : SL2 := ⟨eucC w, by rw [det_eucC, hw]⟩
  have ew : w = co C.1 := (co_eucC w).symm
  have ew' : w' = co (A.1 * C.1 * B.1ᵀ) := by rw [← co_eucC w', e]
  have eη : η' = tr A.1 B.1 η := by rw [← co_eucC η', e']; rfl
  -- the defect as a linear map of `η`
  let D (z : ℂ) (A B C : SL2) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
    ℓ ∘ₗ T.rot (A, B) ∘ₗ LinearMap.proj β' ∘ₗ LinearMap.proj β ∘ₗ Phi p c (co C.1) -
      (z ^ 2 * (A⁻¹).1 β β) • ∑ γ, (B⁻¹).1 β' γ •
        (ℓ ∘ₗ LinearMap.proj γ ∘ₗ LinearMap.proj β ∘ₗ Phi p c (co (A.1 * C.1 * B.1ᵀ)) ∘ₗ tr A.1 B.1)
  suffices H : ∀ ν, D z A B C (Pi.single ν 1) = 0 by
    have : D z A B C = 0 := LinearMap.pi_ext' fun ν => LinearMap.ext_ring (by simpa using H ν)
    have := LinearMap.congr_fun this η
    simpa [D, ← ew, ← ew', ← eη] using this
  intro ν
  choose q hq using fun X => hT.rot_poly X ℓ
  let ι := Bool ⊕ (Bool × Fin 2 × Fin 2)
  let a (x : ι → ℂ) : M2 := !![x (.inl true), 0; 0, x (.inl false)]
  let a' (x : ι → ℂ) : M2 := !![x (.inl false), 0; 0, x (.inl true)]
  let b (x : ι → ℂ) : M2 := !![x (.inr (false, 0, 0)), x (.inr (false, 0, 1)); x (.inr (false, 1, 0)), x (.inr (false, 1, 1))]
  let b' (x : ι → ℂ) : M2 := !![x (.inr (false, 1, 1)), -x (.inr (false, 0, 1)); -x (.inr (false, 1, 0)), x (.inr (false, 0, 0))]
  let g (x : ι → ℂ) : M2 := !![x (.inr (true, 0, 0)), x (.inr (true, 0, 1)); x (.inr (true, 1, 0)), x (.inr (true, 1, 1))]
  let F (x : ι → ℂ) : ℂ := ∑ j, (p j).eval (co (g x)) *
      (q (c (j, ν, β, β'))).eval (fun i => if i.1 then a x i.2.1 i.2.2 else b x i.2.1 i.2.2) -
    (x (.inl true) ^ 2 * a' x β β) * ∑ γ, b' x β' γ * ∑ j, ∑ ν', ((p j).eval (co (a x * g x * (b x)ᵀ)) *
      co (a x * eucC (Pi.single ν 1) * (b x)ᵀ) ν') * ℓ (c (j, ν', β, γ))
  have pa : PolM a := fun i j => by
    fin_cases i <;> fin_cases j <;> first | exact Pol.var _ | exact Pol.const _
  have pa' : PolM a' := fun i j => by
    fin_cases i <;> fin_cases j <;> first | exact Pol.var _ | exact Pol.const _
  have pb : PolM b := fun i j => by fin_cases i <;> fin_cases j <;> exact Pol.var _
  have pb' : PolM b' := fun i j => by
    fin_cases i <;> fin_cases j <;> first | exact Pol.var _ | exact (Pol.var _).neg
  have pg : PolM g := fun i j => by fin_cases i <;> fin_cases j <;> exact Pol.var _
  have ev {κ : Type} (r : MvPolynomial κ ℂ) : Pol fun y => r.eval y := ⟨r, fun _ => rfl⟩
  have pF1 : Pol fun x => ∑ j, (p j).eval (co (g x)) *
      (q (c (j, ν, β, β'))).eval (fun i => if i.1 then a x i.2.1 i.2.2 else b x i.2.1 i.2.2) :=
    Pol.sum _ fun j => (Pol.comp (ev _) pg.co).mul (Pol.comp (ev _) fun i => by
      obtain ⟨i, k, l⟩ := i
      cases i
      · exact pb k l
      · exact pa k l)
  have pE : PolM fun _ : ι → ℂ => eucC (Pi.single ν 1) := fun i j => Pol.const _
  have pF2 (ν') : Pol fun x => co (a x * eucC (Pi.single ν 1) * (b x)ᵀ) ν' := ((pa.mul pE).mul pb.tr).co ν'
  have pF3 (j) : Pol fun x => (p j).eval (co (a x * g x * (b x)ᵀ)) := Pol.comp (ev _) ((pa.mul pg).mul pb.tr).co
  have pF4 : Pol fun x => ∑ γ, b' x β' γ * ∑ j, ∑ ν', ((p j).eval (co (a x * g x * (b x)ᵀ)) *
      co (a x * eucC (Pi.single ν 1) * (b x)ᵀ) ν') * ℓ (c (j, ν', β, γ)) :=
    Pol.sum _ fun γ => (pb' β' γ).mul (Pol.sum _ fun j => Pol.sum _ fun ν' => ((pF3 j).mul (pF2 ν')).mul (.const _))
  have pF5 : Pol fun x => x (.inl true) ^ 2 * a' x β β := by
    simp only [pow_two]
    exact ((Pol.var _).mul (Pol.var _)).mul (pa' β β)
  have pF : Pol F := pF1.sub (pF5.mul pF4)
  let X (z : ℂ) (B C : SL2) : ι → ℂ := Sum.elim (fun b => if b then z else z⁻¹) (entries C B)
  have val (z : ℂ) (A B C : SL2) (hA : A.1 = !![z, 0; 0, z⁻¹]) : F (X z B C) = D z A B C (Pi.single ν 1) := by
    have hi : (A⁻¹).1 = !![z⁻¹, 0; 0, z] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, hA, Matrix.adjugate_fin_two_of]; simp
    have hBi : (B⁻¹).1 = !![B.1 1 1, -B.1 0 1; -B.1 1 0, B.1 0 0] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    have xa : a (X z B C) = A.1 := by rw [hA]; simp [a, X]
    have xa' : a' (X z B C) = (A⁻¹).1 := by rw [hi]; simp [a', X]
    have xb : b (X z B C) = B.1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have xb' : b' (X z B C) = (B⁻¹).1 := by rw [hBi]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    have xg : g (X z B C) = C.1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have x0 : X z B C (.inl true) = z := rfl
    simp only [F, xa, xa', xb, xb', xg, x0, D, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.proj_apply, Phi_single, map_sum, map_smul, smul_eq_mul, hq]
    congr 1
    refine congrArg _ (Finset.sum_congr rfl fun γ _ => congrArg _ ?_)
    rw [Phi_apply]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  -- first the unitary points
  have s1 (z : ℂ) (nz : ‖z‖ = 1) (B C : SL2) (uB : B.1 ∈ unitary M2) (uC : C.1 ∈ unitary M2) :
      F (X z B C) = 0 := by
    have z0 : z ≠ 0 := fun e => by simp [e] at nz
    let A : SL2 := ⟨!![z, 0; 0, z⁻¹], by rw [det_fin_two_of]; field_simp⟩
    have cz : conj z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, nz]; simp
    have uA : A.1 ∈ unitary M2 := by
      have : star A.1 * A.1 = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [A, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, cz, z0]
      exact unitary.mem_iff.mpr ⟨this, mul_eq_one_comm.mp this⟩
    rw [val z A B C rfl]
    have uT : B.1ᵀ ∈ unitary M2 := by
      have k := unitary.mem_iff.mp uB
      have sB : star B.1ᵀ = (star B.1)ᵀ := by ext i j; simp [Matrix.star_apply]
      rw [unitary.mem_iff, sB, ← Matrix.transpose_mul, ← Matrix.transpose_mul, k.1, k.2]
      simp
    have mv (C : SL2) (uC : C.1 ∈ unitary M2) : ∃ w : E4, ‖w‖ = 1 ∧ euc w = A.1 * C.1 * B.1ᵀ :=
      real_of ⟨A.1 * C.1 * B.1ᵀ, by simp [Matrix.det_mul, A.2, B.2, C.2]⟩ (mul_mem (mul_mem uA uC) uT)
    obtain ⟨w, nw, ew⟩ := real_of C uC
    obtain ⟨w', nw', ew'⟩ := mv C uC
    let η : E4 := EuclideanSpace.single ν 1
    have nη : ‖η‖ = 1 := by simp [η]
    obtain ⟨η', -, eη'⟩ := mv (Pole.A η nη) (Pole.A_unitary η nη)
    have k := h z A B rfl uA uB w w' η η' nw nw' (by rw [ew', ew]) eη' β β'
    have c1 : (fun μ => (w μ : ℂ)) = co C.1 := by rw [← ew, ← eucC_real, co_eucC]
    have c2 : (fun μ => (w' μ : ℂ)) = co (A.1 * C.1 * B.1ᵀ) := by rw [← ew', ← eucC_real, co_eucC]
    have c3 : (fun μ => (η μ : ℂ)) = Pi.single ν 1 := by
      funext μ; simp only [η, EuclideanSpace.single_apply, Pi.single_apply]; split_ifs <;> simp
    have c4 : (fun μ => (η' μ : ℂ)) = tr A.1 B.1 (Pi.single ν 1) := by
      rw [← co_eucC fun μ => (η' μ : ℂ), eucC_real, eη', ← c3]; rfl
    rw [c1, c2, c3, c4] at k
    have := congrArg ℓ k
    simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, sub_eq_zero]
    rw [this]
    simp only [map_sum, map_smul]
  have s2 (z : ℂ) (nz : ‖z‖ = 1) (B C : SL2) : F (X z B C) = 0 := by
    obtain ⟨P, hP⟩ : Pol fun y : Bool × Fin 2 × Fin 2 → ℂ => F (Sum.elim (fun b => if b then z else z⁻¹) y) :=
      pF.comp fun i => by
        cases i with
        | inl b => exact Pol.const _
        | inr b => exact Pol.var _
    exact (hP _).trans (hU P (fun C B uC uB => (hP _).symm.trans (s1 z nz B C uB uC)) C B)
  have z0 : z ≠ 0 := by
    rintro rfl
    have := A.2
    rw [hA, det_fin_two_of] at this
    simp at this
  rw [← val z A B C hA]
  exact circle_dense (f := fun u => F (Sum.elim u (entries C B))) (pF.comp fun i => by
        cases i with
        | inl b => exact Pol.var _
        | inr b => exact Pol.const _) (fun z nz => s2 z nz B C) z z0

/-- the equivariant coefficients -/
def eqvSub (p : J → MvPolynomial (Fin 4) ℂ) (N : ℕ) : Submodule ℂ (J × Fin 4 × Fin 2 × Fin 2 → T.dim N) where
  carrier := {c | Eqv p fun i => (c i : T.L)}
  zero_mem' := by
    intro z A B _ _ _ w w' η η' _ _ _ _ β β'
    simp [Phi_apply]
  add_mem' {c d} hc hd := by
    intro z A B h1 h2 h3 w w' η η' h4 h5 h6 h7 β β'
    have e (w η : Fin 4 → ℂ) (β β') : Phi p (fun i => ((c + d) i : T.L)) w η β β' =
        Phi p (fun i => (c i : T.L)) w η β β' + Phi p (fun i => (d i : T.L)) w η β β' := by
      simp only [Phi_apply, Pi.add_apply, Submodule.coe_add, smul_add, Finset.sum_add_distrib]
    simp only [e, map_add, smul_add, Finset.sum_add_distrib,
      hc z A B h1 h2 h3 w w' η η' h4 h5 h6 h7 β β', hd z A B h1 h2 h3 w w' η η' h4 h5 h6 h7 β β']
  smul_mem' t c hc := by
    intro z A B h1 h2 h3 w w' η η' h4 h5 h6 h7 β β'
    have e (w η : Fin 4 → ℂ) (β β') : Phi p (fun i => ((t • c) i : T.L)) w η β β' =
        t • Phi p (fun i => (c i : T.L)) w η β β' := by
      simp only [Phi_apply, Pi.smul_apply, Submodule.coe_smul, Finset.smul_sum, smul_comm t]
    simp only [e, map_smul, hc z A B h1 h2 h3 w w' η η' h4 h5 h6 h7 β β', Finset.smul_sum, smul_comm t]

/-- `Phi` is linear in the coefficients. -/
def Lam (p : J → MvPolynomial (Fin 4) ℂ) (N : ℕ) (w η : Fin 4 → ℂ) (β β' : Fin 2) :
    eqvSub (T := T) p N →ₗ[ℂ] T.L where
  toFun d := Phi p (fun i => (d.1 i : T.L)) w η β β'
  map_add' d d' := by
    simp only [Phi_apply, Submodule.coe_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' t d := by
    simp only [Phi_apply, Submodule.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_comm t, RingHom.id_apply]

theorem Lam_apply (p : J → MvPolynomial (Fin 4) ℂ) (N : ℕ) (w η : Fin 4 → ℂ) (β β' : Fin 2)
    (d : eqvSub (T := T) p N) : Lam p N w η β β' d = Phi p (fun i => (d.1 i : T.L)) w η β β' := rfl

end WardProof.AngularFrame

open WardProof.AngularFrame Theory in
/-- **N13.** For each `s` the restriction of `Z'_s` to real unit directions is one of a finite-dimensional space of
polynomial maps (N6). By the exact covariance it lies in the equivariant subspace, whose elements are equivariant for all
complex pairs by density. A basis of that subspace is the frame. -/
theorem WardProof.AngularFrame : Stmt.RotationCovariance → Ward.AngularFinite → Ward.StarDescent →
    Ward.UnitaryDense → Ward.AngularFrame := by
  intro hR hF hD hU T hT N M S hN hM b hb
  classical
  have ha := (hD T hT).1
  have φd := hT.φ_dim.2
  have dn {k : ℕ} (hk : k ≤ N) {V} (h : V ∈ T.dim k) := hT.dim_mono hk h
  have dm {k : ℕ} (hk : k ≤ M) {V} (h : V ∈ T.dim k) := hT.dim_mono hk h
  -- the four products of each pair of indices
  let V (q : Fin 4 × Fin 4 × Fin 4) : T.L := ![b q.1 q.2.1, T.φb, T.abar q.1, T.abar q.2.1] q.2.2
  let W' (q : Fin 4 × Fin 4 × Fin 4) : T.L := ![T.φb, b q.1 q.2.1, T.abar q.2.1, T.abar q.1] q.2.2
  let sg : Fin 4 → ℂ := ![1, -1, 1, 1]
  have hV q : V q ∈ T.dim N := by
    obtain ⟨ν, μ, i⟩ := q
    fin_cases i
    · exact dn hN (hb.1 ν μ).1
    · exact dn (by omega) φd
    · exact dn (by omega) (ha ν).1
    · exact dn (by omega) (ha μ).1
  have hW q : W' q ∈ T.dim M := by
    obtain ⟨ν, μ, i⟩ := q
    fin_cases i
    · exact dm (by omega) φd
    · exact dm hM (hb.1 ν μ).1
    · exact dm (by omega) (ha μ).1
    · exact dm (by omega) (ha ν).1
  choose K p a Z hS hZ using fun q => hF T hT N M S (V q) (hV q) (W' q) (hW q)
  let J := Σ q : Fin 4 × Fin 4 × Fin 4, Fin (K q)
  let P : J → MvPolynomial (Fin 4) ℂ := fun j => p j.1 j.2
  let c (s : ℝ) : J × Fin 4 × Fin 2 × Fin 2 → T.dim S.order := fun i =>
    (if i.1.1.1 = i.2.1 then ((s / 2 : ℝ) : ℂ) * tm i.1.1.2.1 i.2.2.1 i.2.2.2 * sg i.1.1.2.2 else 0) •
      ⟨Z i.1.1 i.1.2 s, (hZ i.1.1 i.1.2).1 s⟩
  have rep (s : ℝ) (s0 : 0 < s) (s1 : s ≤ S.r₀ (1 / 2)) (w η : E4) (nw : ‖w‖ = 1) (β β') :
      T.bi (fun μ => Theory.zD S b μ s w η) β β' =
        Phi P (fun i => (c s i : T.L)) (fun μ => (w μ : ℂ)) (fun μ => (η μ : ℂ)) β β' := by
    have k (ν μ : Fin 4) : S.dAt (b ν μ) T.φb s w - S.dAt T.φb (b ν μ) s w +
        S.dAt (T.abar ν) (T.abar μ) s w + S.dAt (T.abar μ) (T.abar ν) s w =
        ∑ i, sg i • ∑ k, (p (ν, μ, i) k).eval (fun μ => (w μ : ℂ)) • Z (ν, μ, i) k s := by
      simp only [← (hS _ s s0 s1 w nw).2]
      simp [Fin.sum_univ_four, sg, V, W', sub_eq_add_neg]
    simp only [Theory.bi, Theory.zD, k, Phi_apply, J, P, c, Fintype.sum_sigma, Fintype.sum_prod_type, Submodule.coe_smul]
    simp only [ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_
    congr 1
    push_cast
    ring
  haveI := hT.dim_finite S.order
  let E : Submodule ℂ (J × Fin 4 × Fin 2 × Fin 2 → T.dim S.order) := eqvSub P S.order
  have cE (s : ℝ) (s0 : 0 < s) (s1 : s ≤ S.r₀ (1 / 2)) : c s ∈ E := by
    intro z A B hA uA uB w w' η η' nw nw' ew eη β β'
    simp only [← rep s s0 s1 _ _ nw, ← rep s s0 s1 _ _ nw']
    exact FrameRot.zD_rot hR hD hT S hN hM b hb z A B hA uA uB s w w' η η' ew eη β β'
  let B := Module.finBasis ℂ E
  refine ⟨_, fun k s => if h : 0 < s ∧ s ≤ S.r₀ (1 / 2) then B.repr ⟨c s, cE s h.1 h.2⟩ k else 0,
    fun k w => Phi P (fun i => ((B k : E).1 i : T.L)) w, fun k β β' ℓ => ?_, fun s s0 s1 w η nw β β' => ?_,
    fun k z A B' hA w η w' η' hw e e' β β' => ?_⟩
  · refine ⟨∑ j, ∑ ν, MvPolynomial.rename Sum.inl (P j) * .X (.inr ν) * .C (ℓ ((B k : E).1 (j, ν, β, β') : T.L)),
      fun w η => ?_⟩
    simp only [Phi_apply, map_sum, map_smul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_rename,
      smul_eq_mul, Sum.elim_inr]
    rfl
  · have hΛ (d : E) := Lam_apply (T := T) P S.order (fun μ => (w μ : ℂ)) (fun μ => (η μ : ℂ)) β β' d
    rw [rep s s0 s1 w η nw, ← hΛ ⟨c s, cE s s0 s1⟩]
    conv_lhs => rw [← B.sum_repr ⟨c s, cE s s0 s1⟩]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [dif_pos (And.intro s0 s1), map_smul, hΛ]
  · exact Eqv.extend hU hT (B k).2 z A B' hA w η w' η' hw e e' β β'

end GoT
