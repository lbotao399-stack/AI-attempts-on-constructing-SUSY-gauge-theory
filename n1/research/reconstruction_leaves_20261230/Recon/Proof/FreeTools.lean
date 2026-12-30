import Recon.Stmt.FreeDefs

/-!
# Tools for the free multiplet

* Part 1, for any `Sup U W`: algebra maps that agree on letters (`hom_ext`), the sign `sg σ`, the product rule of derivations (`IsDer`, `isDer_der`),
  derivations that agree on letters (`IsDer.ext`), an algebra map and a derivation (`IsDer.comp_hom`), the anticommutator of odd
  derivations (`IsDer.anti`).
* Part 2: the values of `Qb`, `Q`, `hom`, `Dd`, `vf`, `red`, `rotA`, `par`, `colour` on `ev l`, `od l` and on the four types of
  letters `lam`, `lamb`, `Ff`, `Fbar`.
* Part 3: `div` and `r0` on `Spin`; `Wd` and products; the induction principles `alg_ind`, `alg_ext`, `der_ext`.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-! ## Any commuting and anticommuting letters -/

section Gen
variable {U W U' W' : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U'] [Module ℂ U'] [AddCommGroup W'] [Module ℂ W']
variable {B : Type} [Ring B] [Algebra ℂ B]

/-- Algebra maps that agree on the letters are equal. -/
theorem hom_ext {φ ψ : Sup U W →ₐ[ℂ] B} (e : ∀ u, φ (ev u) = ψ (ev u)) (o : ∀ w, φ (od w) = ψ (od w)) (x) : φ x = ψ x :=
  ind (C := fun x => φ x = ψ x) (fun r => by beta_reduce; rw [AlgHom.commutes, AlgHom.commutes]) e o
    (fun x y hx hy => by beta_reduce at *; rw [map_mul, map_mul, hx, hy]) (fun x y hx hy => by beta_reduce at *; rw [map_add, map_add, hx, hy]) x

@[simp] theorem sub_ev (f : U →ₗ[ℂ] U') (g : W →ₗ[ℂ] W') (u) : sub f g (ev u) = ev (f u) := lift_ev _ _
@[simp] theorem sub_od (f : U →ₗ[ℂ] U') (g : W →ₗ[ℂ] W') (w) : sub f g (od w) = od (g w) := lift_od _ _

/-- The factor `σ` for each anticommuting letter. -/
def sg (σ : ℂ) : Sup U W →ₐ[ℂ] Sup U W := sub .id (σ • .id)
@[simp] theorem sg_ev (σ : ℂ) (u) : sg σ (ev u : Sup U W) = ev u := sub_ev _ _ _
@[simp] theorem sg_od (σ : ℂ) (w) : sg σ (od w : Sup U W) = σ • od w := by simp [sg]
@[simp] theorem sg_one (x : Sup U W) : sg 1 x = x := hom_ext (ψ := .id ℂ _) (by simp) (by simp) x
theorem sg_sg (σ τ : ℂ) (x : Sup U W) : sg σ (sg τ x) = sg (σ * τ) x :=
  hom_ext (φ := (sg σ).comp (sg τ)) (by simp) (fun w => by simp [smul_smul, mul_comm]) x
theorem sub_sg (σ : ℂ) (f : U →ₗ[ℂ] U') (g : W →ₗ[ℂ] W') (x) : sub f g (sg σ x) = sg σ (sub f g x) :=
  hom_ext (φ := (sub f g).comp (sg σ)) (ψ := (sg σ).comp (sub f g)) (by simp) (by simp) x

/-- The product rule of an even (`σ = 1`) or odd (`σ = -1`) derivation. -/
def IsDer (σ : ℂ) (D : Module.End ℂ (Sup U W)) : Prop := ∀ x y, D (x * y) = sg σ x * D y + D x * y

variable {σ : ℂ} {D₀ : U →ₗ[ℂ] Sup U W} {D₁ : W →ₗ[ℂ] Sup U W}

@[simp] theorem der_c (h : Ok σ D₀ D₁) : der h 1 = 0 := by simpa using der_one h 1
@[simp] theorem der_ev' (h : Ok σ D₀ D₁) (u) : der h (ev u) = D₀ u := by simpa using der_ev h u 1
@[simp] theorem der_od' (h : Ok σ D₀ D₁) (w) : der h (od w) = D₁ w := by simpa using der_od h w 1

theorem isDer_der (h : Ok σ D₀ D₁) : IsDer σ (der h) := fun x y => by
  refine indl (C := fun x => der h (x * y) = sg σ x * der h y + der h x * y) (fun r => ?_) (fun r x hx => ?_) (fun u x hx => ?_) (fun w x hx => ?_)
    (fun x x' hx hx' => ?_) x <;> beta_reduce at *
  · rw [der_one, ← Algebra.smul_def, map_smul, AlgHom.commutes, ← Algebra.smul_def, zero_mul, add_zero]
  · rw [smul_mul_assoc, map_smul, map_smul, map_smul, hx, smul_add, smul_mul_assoc, smul_mul_assoc]
  · rw [mul_assoc, der_ev, hx, der_ev, map_mul, sg_ev]; noncomm_ring
  · rw [mul_assoc, der_od, hx, der_od, map_mul, sg_od]; simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_assoc]; abel
  · rw [add_mul, map_add, map_add, map_add, hx, hx']; noncomm_ring

variable {D D' : Module.End ℂ (Sup U W)}

theorem IsDer.one (h : IsDer σ D) : D 1 = 0 := by simpa using h 1 1
theorem IsDer.c (h : IsDer σ D) (r : ℂ) : D (algebraMap ℂ _ r) = 0 := by rw [Algebra.algebraMap_eq_smul_one, map_smul, h.one, smul_zero]
theorem IsDer.add (h : IsDer σ D) (h' : IsDer σ D') : IsDer σ (D + D') := fun x y => by
  rw [LinearMap.add_apply, h, h', LinearMap.add_apply, LinearMap.add_apply]; noncomm_ring
theorem IsDer.smul (h : IsDer σ D) (c : ℂ) : IsDer σ (c • D) := fun x y => by
  rw [LinearMap.smul_apply, h, LinearMap.smul_apply, LinearMap.smul_apply, smul_add, mul_smul_comm, smul_mul_assoc]
theorem isDer_zero : IsDer σ (0 : Module.End ℂ (Sup U W)) := fun x y => by simp

/-- Two maps with the same product rule along `φ`, `ψ` that agree on the letters are equal. -/
theorem tw_ext {φ ψ : Sup U W →ₐ[ℂ] B} {S T : Sup U W →ₗ[ℂ] B} (hS : ∀ x y, S (x * y) = ψ x * S y + S x * φ y)
    (hT : ∀ x y, T (x * y) = ψ x * T y + T x * φ y) (e : ∀ u, S (ev u) = T (ev u)) (o : ∀ w, S (od w) = T (od w)) (x) : S x = T x := by
  have hs : S 1 = 0 := by simpa using hS 1 1
  have ht : T 1 = 0 := by simpa using hT 1 1
  refine ind (C := fun x => S x = T x) (fun r => ?_) e o (fun x y hx hy => ?_) (fun x y hx hy => ?_) x <;> beta_reduce at *
  · rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hs, ht]
  · rw [hS, hT, hx, hy]
  · rw [map_add, map_add, hx, hy]

/-- Derivations that agree on the letters are equal. -/
theorem IsDer.ext (h : IsDer σ D) (h' : IsDer σ D') (e : ∀ u, D (ev u) = D' (ev u)) (o : ∀ w, D (od w) = D' (od w)) (x) : D x = D' x :=
  tw_ext (φ := .id ℂ _) (ψ := sg σ) h h' e o x

/-- An algebra map that keeps the parity intertwines two derivations, up to a factor `c`, if it does so on the letters. -/
theorem IsDer.comp_hom {D' : Module.End ℂ (Sup U' W')} (h : IsDer σ D) (h' : IsDer σ D') {φ : Sup U W →ₐ[ℂ] Sup U' W'}
    (s : ∀ x, φ (sg σ x) = sg σ (φ x)) (c : ℂ) (e : ∀ u, φ (D (ev u)) = c • D' (φ (ev u))) (o : ∀ w, φ (D (od w)) = c • D' (φ (od w))) (x) :
    φ (D x) = c • D' (φ x) :=
  tw_ext (φ := φ) (ψ := φ.comp (sg σ)) (S := φ.toLinearMap ∘ₗ D) (T := c • D' ∘ₗ φ.toLinearMap)
    (fun x y => by simp [h x y])
    (fun x y => by simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, h' (φ x), smul_add, AlgHom.comp_apply, s,
      mul_smul_comm, smul_mul_assoc]) e o x

/-- The anticommutator of two odd derivations is an even derivation. The premises hold for letters that go to letters (`odd_sg`). -/
theorem IsDer.anti (h : IsDer (-1) D) (h' : IsDer (-1) D') (s : ∀ x, sg (-1) (D x) = -D (sg (-1) x)) (s' : ∀ x, sg (-1) (D' x) = -D' (sg (-1) x)) :
    IsDer 1 (D ∘ₗ D' + D' ∘ₗ D) := fun x y => by
  have q : sg (-1) (sg (-1) x) = x := by rw [sg_sg]; norm_num
  simp only [LinearMap.add_apply, LinearMap.comp_apply, sg_one, h x, h' x, map_add, h (sg _ x), h' (sg _ x), h (D' x), h' (D x), q, s, s']
  noncomm_ring

/-- An odd derivation that maps letters to letters anticommutes with the parity. -/
theorem odd_sg {f : U →ₗ[ℂ] W} {g : W →ₗ[ℂ] U} (h : IsDer (-1) D) (e : ∀ u, D (ev u) = od (f u)) (o : ∀ w, D (od w) = ev (g w)) (x) :
    sg (-1) (D x) = -D (sg (-1) x) := by
  have := h.comp_hom h (φ := sg (-1)) (fun _ => rfl) (-1) (fun u => by simp [e]) (fun w => by simp [o]) x
  rwa [neg_one_smul] at this

end Gen

/-! ## The values on letters -/

@[simp] theorem cw_apply (h : Spin × Spin →ₗ[ℂ] Spin × Spin) (l : Lett) (c) : cw h l c = h (l c) := rfl
@[simp] theorem m₁_apply (p : Spin) (l : Lett) (c) : m₁ p l c = (p * (l c).1, 0) := rfl
@[simp] theorem m₂_apply (p : Spin) (l : Lett) (c) : m₂ p l c = (0, p * (l c).2) := rfl

/-- The substitution `μ_α ↦ (g₁⁻¹ μ)_α`, `μ̄_α ↦ (g₂⁻¹ μ̄)_α` of `rotA`. -/
def rS (g : GoT.SL2 × GoT.SL2) : Spin →ₐ[ℂ] Spin :=
  MvPolynomial.aeval (Sum.elim (fun α => ∑ β, ((g.1⁻¹).1 α β) • μ β) fun α => ∑ β, ((g.2⁻¹).1 α β) • μb β)
@[simp] theorem rS_μ (g) (α) : rS g (μ α) = ∑ β, ((g.1⁻¹).1 α β) • μ β := by simp [rS]
@[simp] theorem rS_μb (g) (α) : rS g (μb α) = ∑ β, ((g.2⁻¹).1 α β) • μb β := by simp [rS]
theorem rS_μb_left (A) (α) : rS (A, 1) (μb α) = μb α := by simp [Matrix.one_apply]
theorem rS_μ_right (A) (α) : rS (1, A) (μ α) = μ α := by simp [Matrix.one_apply]

theorem par_eq : par = sg (-1) := congrArg (sub .id) (LinearMap.ext fun l => (neg_one_smul ℂ l).symm)
theorem par_par (x) : par (par x) = x := by rw [par_eq, sg_sg]; norm_num

section
variable (α : Fin 2) (p q : ℕ) (g : GoT.SL2 × GoT.SL2) (R : Matrix (Fin 3) (Fin 3) ℝ) (l : Lett)

theorem Qb_ev : Qb α (ev l) = od (m₁ (μb α) l) := der_ev' _ _
theorem Qb_od : Qb α (od l) = ev (m₂ (μb α) l) := der_od' _ _
theorem Q_ev : Q α (ev l) = od (m₂ (μ α) l) := der_ev' _ _
theorem Q_od : Q α (od l) = ev (m₁ (μ α) l) := der_od' _ _
theorem hom_ev : hom (ev l) = od fun c => (0, div (l c).2) := der_ev' _ _
theorem hom_od : hom (od l) = ev fun c => (div (l c).1, 0) := der_od' _ _
theorem Dd_ev : Dd α (ev l) = ev fun c => (μ α * μb 0 * (l c).1, μ α * μb 0 * (l c).2) := der_ev' _ _
theorem Dd_od : Dd α (od l) = od fun c => (μ α * μb 0 * (l c).1, μ α * μb 0 * (l c).2) := der_od' _ _
theorem vf_ev : vf p q (ev l) = ev fun c => (vfS p q (l c).1, vfS p q (l c).2) := der_ev' _ _
theorem vf_od : vf p q (od l) = od fun c => (vfS p q (l c).1, vfS p q (l c).2) := der_od' _ _
theorem red_ev : red (ev l) = ev fun c => (0, r0 (l c).2) := sub_ev _ _ _
theorem red_od : red (od l) = od fun c => (r0 (l c).1, 0) := sub_od _ _ _
theorem rotA_ev : rotA g (ev l) = ev fun c => (rS g (l c).1, rS g (l c).2) := sub_ev _ _ _
theorem rotA_od : rotA g (od l) = od fun c => (rS g (l c).1, rS g (l c).2) := sub_od _ _ _
theorem par_ev : par (ev l) = ev l := sub_ev _ _ _
theorem par_od : par (od l) = -od l := by rw [par_eq, sg_od, neg_one_smul]
theorem colour_ev : colour R (ev l) = ev fun c => ∑ c', (R c c' : ℂ) • l c' := by
  refine (sub_ev _ _ _).trans (congrArg ev ?_); funext c; simp
theorem colour_od : colour R (od l) = od fun c => ∑ c', (R c c' : ℂ) • l c' := by
  refine (sub_od _ _ _).trans (congrArg od ?_); funext c; simp

theorem isDer_Qb : IsDer (-1) (Qb α) := isDer_der _
theorem isDer_Q : IsDer (-1) (Q α) := isDer_der _
theorem isDer_hom : IsDer (-1) hom := isDer_der _
theorem isDer_Dd : IsDer 1 (Dd α) := isDer_der _
theorem isDer_vf : IsDer 1 (vf p q) := isDer_der _

variable (x y : Alg)
/-- Product rules. -/
theorem Qb_mul : Qb α (x * y) = par x * Qb α y + Qb α x * y := by rw [par_eq]; exact isDer_Qb α x y
theorem Q_mul : Q α (x * y) = par x * Q α y + Q α x * y := by rw [par_eq]; exact isDer_Q α x y
theorem hom_mul : hom (x * y) = par x * hom y + hom x * y := by rw [par_eq]; exact isDer_hom x y
theorem Dd_mul : Dd α (x * y) = x * Dd α y + Dd α x * y := by simpa using isDer_Dd α x y
theorem vf_mul : vf p q (x * y) = x * vf p q y + vf p q x * y := by simpa using isDer_vf p q x y

/-- The odd derivations anticommute with the parity, the even maps commute with it. -/
theorem par_Qb : par (Qb α x) = -Qb α (par x) := by rw [par_eq]; exact odd_sg (isDer_Qb α) (Qb_ev α) (Qb_od α) x
theorem par_Q : par (Q α x) = -Q α (par x) := by rw [par_eq]; exact odd_sg (isDer_Q α) (Q_ev α) (Q_od α) x
theorem par_hom : par (hom x) = -hom (par x) := by
  rw [par_eq]
  exact odd_sg (f := cw (.inr ℂ _ _ ∘ₗ div ∘ₗ .snd ℂ _ _)) (g := cw (.inl ℂ _ _ ∘ₗ div ∘ₗ .fst ℂ _ _)) isDer_hom hom_ev hom_od x
theorem par_red : par (red x) = red (par x) := by rw [par_eq]; exact (sub_sg _ _ _ _).symm
theorem par_rotA : par (rotA g x) = rotA g (par x) := by rw [par_eq]; exact (sub_sg _ _ _ _).symm
theorem par_colour : par (colour R x) = colour R (par x) := by rw [par_eq]; exact (sub_sg _ _ _ _).symm

end

/-! ## The four types of letters -/

/-- The letter `F` with colour `c` and polynomial `p`; the other three types are `lam`, `lamb`, `Fbar`. -/
def Ff (c : Fin 3) (p : Spin) : Alg := ev (Pi.single c (p, 0) : Lett)

section
variable (α : Fin 2) (m n : ℕ) (g : GoT.SL2 × GoT.SL2) (R : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3) (p q : Spin)

theorem single_map (h : Spin × Spin → Spin × Spin) (h0 : h 0 = 0) (x : Spin × Spin) :
    (fun c' => h ((Pi.single c x : Lett) c')) = (Pi.single c (h x) : Lett) := by
  funext c'; by_cases e : c' = c
  · subst e; simp
  · simp [e, h0]

private theorem sm (f₁ f₂ : Spin × Spin → Spin) (h₁ : f₁ 0 = 0) (h₂ : f₂ 0 = 0) (x : Spin × Spin) :
    (fun c' => (f₁ ((Pi.single c x : Lett) c'), f₂ ((Pi.single c x : Lett) c'))) = (Pi.single c (f₁ x, f₂ x) : Lett) :=
  single_map c (fun y => (f₁ y, f₂ y)) (by simp [h₁, h₂]) x

@[simp] theorem Qb_lam : Qb α (lam c p) = 0 := by
  rw [lam, Qb_od, show m₂ (μb α) (Pi.single c (p, 0) : Lett) = 0 from (cw_single _ _ _).trans (by simp), map_zero]
@[simp] theorem Qb_lamb : Qb α (lamb c p) = Fbar c (μb α * p) := by
  rw [lamb, Qb_od, Fbar]; exact congrArg ev ((cw_single _ _ _).trans (by simp))
@[simp] theorem Qb_Ff : Qb α (Ff c p) = lam c (μb α * p) := by
  rw [Ff, Qb_ev, lam]; exact congrArg od ((cw_single _ _ _).trans (by simp))
@[simp] theorem Qb_Fbar : Qb α (Fbar c p) = 0 := by
  rw [Fbar, Qb_ev, show m₁ (μb α) (Pi.single c (0, p) : Lett) = 0 from (cw_single _ _ _).trans (by simp), map_zero]
@[simp] theorem Q_lam : Q α (lam c p) = Ff c (μ α * p) := by
  rw [lam, Q_od, Ff]; exact congrArg ev ((cw_single _ _ _).trans (by simp))
@[simp] theorem Q_lamb : Q α (lamb c p) = 0 := by
  rw [lamb, Q_od, show m₁ (μ α) (Pi.single c (0, p) : Lett) = 0 from (cw_single _ _ _).trans (by simp), map_zero]
@[simp] theorem Q_Ff : Q α (Ff c p) = 0 := by
  rw [Ff, Q_ev, show m₂ (μ α) (Pi.single c (p, 0) : Lett) = 0 from (cw_single _ _ _).trans (by simp), map_zero]
@[simp] theorem Q_Fbar : Q α (Fbar c p) = lamb c (μ α * p) := by
  rw [Fbar, Q_ev, lamb]; exact congrArg od ((cw_single _ _ _).trans (by simp))

@[simp] theorem hom_lam : hom (lam c p) = Ff c (div p) := by
  rw [lam, hom_od, Ff]; exact congrArg ev (sm c (fun x => div x.1) (fun _ => 0) (by simp) rfl _)
@[simp] theorem hom_lamb : hom (lamb c p) = 0 := by
  rw [lamb, hom_od, sm c (fun x => div x.1) (fun _ => 0) (by simp) rfl]; simp
@[simp] theorem hom_Ff : hom (Ff c p) = 0 := by
  rw [Ff, hom_ev, sm c (fun _ => 0) (fun x => div x.2) rfl (by simp)]; simp
@[simp] theorem hom_Fbar : hom (Fbar c p) = lamb c (div p) := by
  rw [Fbar, hom_ev, lamb]; exact congrArg od (sm c (fun _ => 0) (fun x => div x.2) rfl (by simp) _)

@[simp] theorem red_lam : red (lam c p) = lam c (r0 p) := by
  rw [lam, red_od, lam]; exact congrArg od (sm c (fun x => r0 x.1) (fun _ => 0) (by simp) rfl _)
@[simp] theorem red_lamb : red (lamb c p) = 0 := by
  rw [lamb, red_od, sm c (fun x => r0 x.1) (fun _ => 0) (by simp) rfl]; simp
@[simp] theorem red_Ff : red (Ff c p) = 0 := by
  rw [Ff, red_ev, sm c (fun _ => 0) (fun x => r0 x.2) rfl (by simp)]; simp
@[simp] theorem red_Fbar : red (Fbar c p) = Fbar c (r0 p) := by
  rw [Fbar, red_ev, Fbar]; exact congrArg ev (sm c (fun _ => 0) (fun x => r0 x.2) rfl (by simp) _)

private theorem both (f : Spin →ₗ[ℂ] Spin) (x : Spin × Spin) :
    (fun c' => (f ((Pi.single c x : Lett) c').1, f ((Pi.single c x : Lett) c').2)) = (Pi.single c (f x.1, f x.2) : Lett) :=
  sm c (fun x => f x.1) (fun x => f x.2) (by simp) (by simp) x

@[simp] theorem rotA_lam : rotA g (lam c p) = lam c (rS g p) := by
  rw [lam, rotA_od, lam]; exact congrArg od ((both c (rS g).toLinearMap _).trans (by simp))
@[simp] theorem rotA_lamb : rotA g (lamb c p) = lamb c (rS g p) := by
  rw [lamb, rotA_od, lamb]; exact congrArg od ((both c (rS g).toLinearMap _).trans (by simp))
@[simp] theorem rotA_Ff : rotA g (Ff c p) = Ff c (rS g p) := by
  rw [Ff, rotA_ev, Ff]; exact congrArg ev ((both c (rS g).toLinearMap _).trans (by simp))
@[simp] theorem rotA_Fbar : rotA g (Fbar c p) = Fbar c (rS g p) := by
  rw [Fbar, rotA_ev, Fbar]; exact congrArg ev ((both c (rS g).toLinearMap _).trans (by simp))

@[simp] theorem vf_lam : vf m n (lam c p) = lam c (vfS m n p) := by
  rw [lam, vf_od, lam]; exact congrArg od ((both c (vfS m n) _).trans (by simp))
@[simp] theorem vf_lamb : vf m n (lamb c p) = lamb c (vfS m n p) := by
  rw [lamb, vf_od, lamb]; exact congrArg od ((both c (vfS m n) _).trans (by simp))
@[simp] theorem vf_Ff : vf m n (Ff c p) = Ff c (vfS m n p) := by
  rw [Ff, vf_ev, Ff]; exact congrArg ev ((both c (vfS m n) _).trans (by simp))
@[simp] theorem vf_Fbar : vf m n (Fbar c p) = Fbar c (vfS m n p) := by
  rw [Fbar, vf_ev, Fbar]; exact congrArg ev ((both c (vfS m n) _).trans (by simp))

@[simp] theorem Dd_lam : Dd α (lam c p) = lam c (μ α * μb 0 * p) := by
  rw [lam, Dd_od, lam]; exact congrArg od ((both c (.mulLeft ℂ (μ α * μb 0)) _).trans (by simp [mul_assoc]))
@[simp] theorem Dd_lamb : Dd α (lamb c p) = lamb c (μ α * μb 0 * p) := by
  rw [lamb, Dd_od, lamb]; exact congrArg od ((both c (.mulLeft ℂ (μ α * μb 0)) _).trans (by simp [mul_assoc]))
@[simp] theorem Dd_Ff : Dd α (Ff c p) = Ff c (μ α * μb 0 * p) := by
  rw [Ff, Dd_ev, Ff]; exact congrArg ev ((both c (.mulLeft ℂ (μ α * μb 0)) _).trans (by simp [mul_assoc]))
@[simp] theorem Dd_Fbar : Dd α (Fbar c p) = Fbar c (μ α * μb 0 * p) := by
  rw [Fbar, Dd_ev, Fbar]; exact congrArg ev ((both c (.mulLeft ℂ (μ α * μb 0)) _).trans (by simp [mul_assoc]))

@[simp] theorem par_lam : par (lam c p) = -lam c p := par_od _
@[simp] theorem par_lamb : par (lamb c p) = -lamb c p := par_od _
@[simp] theorem par_Ff : par (Ff c p) = Ff c p := par_ev _
@[simp] theorem par_Fbar : par (Fbar c p) = Fbar c p := par_ev _

/-- The letters as linear maps of the polynomial. -/
def lamL : Spin →ₗ[ℂ] Alg := od ∘ₗ .single ℂ _ c ∘ₗ .inl ℂ _ _
def lambL : Spin →ₗ[ℂ] Alg := od ∘ₗ .single ℂ _ c ∘ₗ .inr ℂ _ _
def FfL : Spin →ₗ[ℂ] Alg := ev ∘ₗ .single ℂ _ c ∘ₗ .inl ℂ _ _
def FbarL : Spin →ₗ[ℂ] Alg := ev ∘ₗ .single ℂ _ c ∘ₗ .inr ℂ _ _
theorem lamL_apply : lamL c p = lam c p := rfl
theorem lambL_apply : lambL c p = lamb c p := rfl
theorem FfL_apply : FfL c p = Ff c p := rfl
theorem FbarL_apply : FbarL c p = Fbar c p := rfl
@[simp] theorem lam_zero : lam c 0 = 0 := map_zero (lamL c)
theorem lam_add : lam c (p + q) = lam c p + lam c q := map_add (lamL c) p q
theorem lam_smul (r : ℂ) : lam c (r • p) = r • lam c p := map_smul (lamL c) r p
@[simp] theorem lamb_zero : lamb c 0 = 0 := map_zero (lambL c)
theorem lamb_add : lamb c (p + q) = lamb c p + lamb c q := map_add (lambL c) p q
theorem lamb_smul (r : ℂ) : lamb c (r • p) = r • lamb c p := map_smul (lambL c) r p
@[simp] theorem Ff_zero : Ff c 0 = 0 := map_zero (FfL c)
theorem Ff_add : Ff c (p + q) = Ff c p + Ff c q := map_add (FfL c) p q
theorem Ff_smul (r : ℂ) : Ff c (r • p) = r • Ff c p := map_smul (FfL c) r p
@[simp] theorem Fbar_zero : Fbar c 0 = 0 := map_zero (FbarL c)
theorem Fbar_add : Fbar c (p + q) = Fbar c p + Fbar c q := map_add (FbarL c) p q
theorem Fbar_smul (r : ℂ) : Fbar c (r • p) = r • Fbar c p := map_smul (FbarL c) r p

/-- A letter is the sum of its two parts for the three colours. -/
theorem ev_sum (l : Lett) : (ev l : Alg) = ∑ c, (Ff c (l c).1 + Fbar c (l c).2) := by
  conv_lhs => rw [← Finset.univ_sum_single l, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Ff, Fbar, ← map_add, ← Pi.single_add]; simp
theorem od_sum (l : Lett) : (od l : Alg) = ∑ c, (lam c (l c).1 + lamb c (l c).2) := by
  conv_lhs => rw [← Finset.univ_sum_single l, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lam, lamb, ← map_add, ← Pi.single_add]; simp

private theorem single_sum (c' : Fin 3) (x : Spin × Spin) : ∑ b, (R c' b : ℂ) • (Pi.single c x : Lett) b = (R c' c : ℂ) • x := by
  rw [Finset.sum_eq_single c (fun b _ hb => by rw [Pi.single_eq_of_ne hb, smul_zero]) (fun h => absurd (Finset.mem_univ c) h), Pi.single_eq_same]

theorem colour_lam : colour R (lam c p) = ∑ c', (R c' c : ℂ) • lam c' p := by
  rw [lam, colour_od, od_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [single_sum]; simp [← lamL_apply, ← lambL_apply]
theorem colour_lamb : colour R (lamb c p) = ∑ c', (R c' c : ℂ) • lamb c' p := by
  rw [lamb, colour_od, od_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [single_sum]; simp [← lamL_apply, ← lambL_apply]
theorem colour_Ff : colour R (Ff c p) = ∑ c', (R c' c : ℂ) • Ff c' p := by
  rw [Ff, colour_ev, ev_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [single_sum]; simp [← FfL_apply, ← FbarL_apply]
theorem colour_Fbar : colour R (Fbar c p) = ∑ c', (R c' c : ℂ) • Fbar c' p := by
  rw [Fbar, colour_ev, ev_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [single_sum]; simp [← FfL_apply, ← FbarL_apply]

theorem letter_lam (a : (Fin 2 → ℕ) × (Fin 2 → ℕ)) : Name.letter (0, c, a) = lam c (Name.poly (0, c, a)) := rfl
theorem letter_lamb (a : (Fin 2 → ℕ) × (Fin 2 → ℕ)) : Name.letter (1, c, a) = lamb c (Name.poly (1, c, a)) := rfl
theorem letter_Ff (a : (Fin 2 → ℕ) × (Fin 2 → ℕ)) : Name.letter (2, c, a) = Ff c (Name.poly (2, c, a)) := rfl
theorem letter_Fbar (a : (Fin 2 → ℕ) × (Fin 2 → ℕ)) : Name.letter (3, c, a) = Fbar c (Name.poly (3, c, a)) := rfl

end

/-- Induction for `Alg`: numbers, the four types of letters, products and sums. -/
theorem alg_ind {C : Alg → Prop} (c : ∀ r : ℂ, C (algebraMap ℂ _ r)) (h₀ : ∀ c p, C (lam c p)) (h₁ : ∀ c p, C (lamb c p)) (h₂ : ∀ c p, C (Ff c p))
    (h₃ : ∀ c p, C (Fbar c p)) (m : ∀ x y, C x → C y → C (x * y)) (a : ∀ x y, C x → C y → C (x + y)) (x) : C x := by
  have z : C 0 := by simpa using c 0
  refine ind c (fun l => ?_) (fun l => ?_) m a x
  · rw [ev_sum]; exact Finset.sum_induction _ C a z fun i _ => a _ _ (h₂ _ _) (h₃ _ _)
  · rw [od_sum]; exact Finset.sum_induction _ C a z fun i _ => a _ _ (h₀ _ _) (h₁ _ _)

/-- Algebra maps that agree on the four types of letters are equal. -/
theorem alg_ext {B : Type} [Ring B] [Algebra ℂ B] {φ ψ : Alg →ₐ[ℂ] B} (h₀ : ∀ c p, φ (lam c p) = ψ (lam c p))
    (h₁ : ∀ c p, φ (lamb c p) = ψ (lamb c p)) (h₂ : ∀ c p, φ (Ff c p) = ψ (Ff c p)) (h₃ : ∀ c p, φ (Fbar c p) = ψ (Fbar c p)) (x) : φ x = ψ x :=
  hom_ext (fun l => by simp only [ev_sum, map_sum, map_add, h₂, h₃]) (fun l => by simp only [od_sum, map_sum, map_add, h₀, h₁]) x

/-- Derivations that agree on the four types of letters are equal. -/
theorem der_ext {σ : ℂ} {D D' : Module.End ℂ Alg} (h : IsDer σ D) (h' : IsDer σ D') (h₀ : ∀ c p, D (lam c p) = D' (lam c p))
    (h₁ : ∀ c p, D (lamb c p) = D' (lamb c p)) (h₂ : ∀ c p, D (Ff c p) = D' (Ff c p)) (h₃ : ∀ c p, D (Fbar c p) = D' (Fbar c p)) (x) : D x = D' x :=
  h.ext h' (fun l => by simp only [ev_sum, map_sum, map_add, h₂, h₃]) (fun l => by simp only [od_sum, map_sum, map_add, h₀, h₁]) x

/-- `IsDer.comp_hom` on the four types of letters: `φ ∘ D = c • D' ∘ φ`. -/
theorem der_comp {σ : ℂ} {D D' : Module.End ℂ Alg} (h : IsDer σ D) (h' : IsDer σ D') {φ : Alg →ₐ[ℂ] Alg} (s : ∀ x, φ (sg σ x) = sg σ (φ x)) (r : ℂ)
    (h₀ : ∀ c p, φ (D (lam c p)) = r • D' (φ (lam c p))) (h₁ : ∀ c p, φ (D (lamb c p)) = r • D' (φ (lamb c p)))
    (h₂ : ∀ c p, φ (D (Ff c p)) = r • D' (φ (Ff c p))) (h₃ : ∀ c p, φ (D (Fbar c p)) = r • D' (φ (Fbar c p))) (x) : φ (D x) = r • D' (φ x) :=
  h.comp_hom h' s r (fun l => by simp only [ev_sum, map_sum, map_add, h₂, h₃, Finset.smul_sum, smul_add])
    (fun l => by simp only [od_sum, map_sum, map_add, h₀, h₁, Finset.smul_sum, smul_add]) x

/-! ## Division by `μ̄_-` -/

theorem div_monomial (m : Fin 2 ⊕ Fin 2 →₀ ℕ) (r : ℂ) : div (MvPolynomial.monomial m r) =
    if m (.inr 0) = 0 then 0 else MvPolynomial.monomial (m - Finsupp.single (.inr 0) 1) r := by
  have e : MvPolynomial.monomial m r = r • MvPolynomial.basisMonomials (Fin 2 ⊕ Fin 2) ℂ m := by simp [MvPolynomial.smul_monomial]
  rw [e, map_smul, div, Basis.constr_basis]
  split_ifs <;> simp [MvPolynomial.smul_monomial]

theorem r0_monomial (m : Fin 2 ⊕ Fin 2 →₀ ℕ) (r : ℂ) : r0 (MvPolynomial.monomial m r) = if m (.inr 0) = 0 then MvPolynomial.monomial m r else 0 := by
  rw [r0, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  split_ifs with h
  · simp [Fintype.prod_sum_type, Fin.prod_univ_two, h, MvPolynomial.algebraMap_eq]
  · simp [Fintype.prod_sum_type, Fin.prod_univ_two, h]

@[simp] theorem r0_μ (α) : r0 (μ α) = μ α := by simp [r0]
@[simp] theorem r0_μb0 : r0 (μb 0) = 0 := by simp [r0]
@[simp] theorem r0_μb1 : r0 (μb 1) = μb 1 := by simp [r0]
theorem r0_r0 (p) : r0 (r0 p) = r0 p := by
  have : r0.comp r0 = r0 := MvPolynomial.algHom_ext fun i => by
    rcases i with i | i
    · exact (congrArg r0 (r0_μ i)).trans rfl
    · fin_cases i
      · exact (congrArg r0 r0_μb0).trans (by rw [map_zero]; exact r0_μb0.symm)
      · exact congrArg r0 r0_μb1
  exact AlgHom.congr_fun this p

@[simp] theorem div_mul (p : Spin) : div (μb 0 * p) = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r => rw [μb, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, div_monomial, if_neg (by simp)]; simp
  | add p q hp hq => rw [mul_add, map_add, hp, hq]
@[simp] theorem div_r0 (p : Spin) : div (r0 p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r => rw [r0_monomial]; split_ifs with h <;> simp [div_monomial, h]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
/-- A polynomial is its part without `μ̄_-` and a multiple of `μ̄_-`. -/
theorem mul_div (p : Spin) : μb 0 * div p = p - r0 p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [r0_monomial, div_monomial]
    split_ifs with h
    · simp
    · rw [μb, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, sub_zero, add_tsub_cancel_of_le]
      simpa [Nat.one_le_iff_ne_zero] using h
  | add p q hp hq => rw [map_add, map_add, mul_add, hp, hq]; ring

/-! ## Graded pieces and products -/

theorem word_mem {S : Set ℕ} {L : List Name} (h : ∀ l ∈ L, l.Good) (w : wt L ∈ S) : word L ∈ Wd S := Submodule.subset_span ⟨L, ⟨h, w⟩, rfl⟩
theorem letter_mem {S : Set ℕ} {l : Name} (h : l.Good) (w : l.wt ∈ S) : l.letter ∈ Wd S := by
  simpa [word] using word_mem (L := [l]) (by simpa using h) (by simpa [wt] using w)
theorem one_mem {S : Set ℕ} (h : 0 ∈ S) : (1 : Alg) ∈ Wd S := by simpa [word] using word_mem (L := []) (by simp) (by simpa [wt] using h)
theorem word_append (L L' : List Name) : word (L ++ L') = word L * word L' := by simp [word]
theorem wt_append (L L' : List Name) : wt (L ++ L') = wt L + wt L' := by simp [wt]
/-- The weights of a product add. -/
theorem mul_mem {S S' S'' : Set ℕ} (h : ∀ a ∈ S, ∀ b ∈ S', a + b ∈ S'') {x y : Alg} (hx : x ∈ Wd S) (hy : y ∈ Wd S') : x * y ∈ Wd S'' := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨L, hL, rfl⟩ := hx; obtain ⟨L', hL', rfl⟩ := hy
    rw [← word_append]
    exact word_mem (fun l hl => (List.mem_append.1 hl).elim (hL.1 l) (hL'.1 l)) (by rw [wt_append]; exact h _ hL.2 _ hL'.2)
  | zero_left => rw [zero_mul]; exact zero_mem _
  | zero_right => rw [mul_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

end Recon.Free
