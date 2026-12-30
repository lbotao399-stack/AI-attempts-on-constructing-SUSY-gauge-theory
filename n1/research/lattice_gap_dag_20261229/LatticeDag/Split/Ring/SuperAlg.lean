import Mathlib

noncomputable section

open scoped Topology
open Matrix

namespace LatticeDag.RingSplit.FreeModel

/-! ## Polynomials in commuting and anticommuting letters -/

section Sup
variable (U W : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

inductive Rel : TensorAlgebra ℂ (U × W) → TensorAlgebra ℂ (U × W) → Prop
  | even (u : U) (x : U × W) : Rel (.ι ℂ (u, 0) * .ι ℂ x) (.ι ℂ x * .ι ℂ (u, 0))
  | odd (w w' : W) : Rel (.ι ℂ (0, w) * .ι ℂ (0, w')) (-(.ι ℂ (0, w') * .ι ℂ (0, w)))

/-- The polynomials in the commuting letters `U` and the anticommuting letters `W`. -/
def Sup : Type := RingQuot (Rel U W)
instance : Ring (Sup U W) := inferInstanceAs (Ring (RingQuot (Rel U W)))
instance : Algebra ℂ (Sup U W) := inferInstanceAs (Algebra ℂ (RingQuot (Rel U W)))

variable {U W}
def mk : TensorAlgebra ℂ (U × W) →ₐ[ℂ] Sup U W := RingQuot.mkAlgHom ℂ (Rel U W)
def ev : U →ₗ[ℂ] Sup U W := (mk.toLinearMap ∘ₗ TensorAlgebra.ι ℂ) ∘ₗ LinearMap.inl ℂ U W
def od : W →ₗ[ℂ] Sup U W := (mk.toLinearMap ∘ₗ TensorAlgebra.ι ℂ) ∘ₗ LinearMap.inr ℂ U W

theorem ev_ev (u u' : U) : (ev u * ev u' : Sup U W) = ev u' * ev u := by
  have := RingQuot.mkAlgHom_rel ℂ (Rel.even u ((u', 0) : U × W)); simpa only [map_mul] using this
theorem ev_od (u : U) (w : W) : (ev u * od w : Sup U W) = od w * ev u := by
  have := RingQuot.mkAlgHom_rel ℂ (Rel.even u ((0, w) : U × W)); simpa only [map_mul] using this
theorem od_od (w w' : W) : (od w * od w' : Sup U W) = -(od w' * od w) := by
  have := RingQuot.mkAlgHom_rel ℂ (Rel.odd (U := U) w w'); simpa only [map_mul, map_neg] using this

theorem ind {C : Sup U W → Prop} (c : ∀ r : ℂ, C (algebraMap ℂ _ r)) (e : ∀ u, C (ev u)) (o : ∀ w, C (od w))
    (m : ∀ x y, C x → C y → C (x * y)) (a : ∀ x y, C x → C y → C (x + y)) (x) : C x := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Rel U W) x
  induction x using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact c r
  | ι x =>
    have : RingQuot.mkAlgHom ℂ (Rel U W) (.ι ℂ x) = ev x.1 + od x.2 := by
      change _ = mk (.ι ℂ (x.1, 0)) + mk (.ι ℂ (0, x.2))
      rw [← map_add, ← map_add]; simp; rfl
    rw [this]; exact a _ _ (e _) (o _)
  | mul x y hx hy => rw [map_mul]; exact m _ _ hx hy
  | add x y hx hy => rw [map_add]; exact a _ _ hx hy

variable {B : Type} [Ring B] [Algebra ℂ B]

/-- `f` and `g` are values for commuting and anticommuting letters. -/
def Com (f : U →ₗ[ℂ] B) (g : W →ₗ[ℂ] B) : Prop :=
  (∀ u u', f u * f u' = f u' * f u) ∧ (∀ u w, f u * g w = g w * f u) ∧ ∀ w w', g w * g w' = -(g w' * g w)

/-- An algebra map is given by its values on the letters. -/
def lift (f : U →ₗ[ℂ] B) (g : W →ₗ[ℂ] B) (h : Com f g) : Sup U W →ₐ[ℂ] B :=
  RingQuot.liftAlgHom ℂ ⟨TensorAlgebra.lift ℂ (f.coprod g), fun x y r => by
    cases r with
    | even u x => simp [h.1 u x.1, h.2.1 u x.2, mul_add, add_mul]
    | odd w w' => simp [h.2.2 w w']⟩

@[simp] theorem lift_ev {f : U →ₗ[ℂ] B} {g : W →ₗ[ℂ] B} (h : Com f g) (u) : lift f g h (ev u) = f u := by
  change RingQuot.liftAlgHom ℂ _ (RingQuot.mkAlgHom ℂ _ (TensorAlgebra.ι ℂ (u, 0))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]; simp
@[simp] theorem lift_od {f : U →ₗ[ℂ] B} {g : W →ₗ[ℂ] B} (h : Com f g) (w) : lift f g h (od w) = g w := by
  change RingQuot.liftAlgHom ℂ _ (RingQuot.mkAlgHom ℂ _ (TensorAlgebra.ι ℂ (0, w))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]; simp

/-- Linear substitution of the letters. -/
def sub {U' W' : Type} [AddCommGroup U'] [Module ℂ U'] [AddCommGroup W'] [Module ℂ W'] (f : U →ₗ[ℂ] U') (g : W →ₗ[ℂ] W') :
    Sup U W →ₐ[ℂ] Sup U' W' :=
  lift (ev ∘ₗ f) (od ∘ₗ g) ⟨fun _ _ => ev_ev _ _, fun _ _ => ev_od _ _, fun _ _ => od_od _ _⟩

/-- The conditions on the values `D₀`, `D₁` on the letters of a derivation that is even (`σ = 1`) or odd (`σ = -1`). -/
def Ok (σ : ℂ) (D₀ : U →ₗ[ℂ] Sup U W) (D₁ : W →ₗ[ℂ] Sup U W) : Prop :=
  σ * σ = 1 ∧ (∀ u u', D₀ u * ev u' = ev u' * D₀ u) ∧ (∀ u w, D₀ u * od w = σ • (od w * D₀ u)) ∧
  (∀ w u, D₁ w * ev u = ev u * D₁ w) ∧ ∀ w w', D₁ w * od w' = -(σ • (od w' * D₁ w))

/-- `[[a, d], [0, b]]`. -/
def tri : (B × B × B) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) B where
  toFun x := !![x.1, x.2.1; 0, x.2.2]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp
theorem tri_mul (x y : B × B × B) : tri x * tri y = tri (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.2.2, x.2.2 * y.2.2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tri, Matrix.mul_apply, Fin.sum_univ_two]

variable {σ : ℂ} {D₀ : U →ₗ[ℂ] Sup U W} {D₁ : W →ₗ[ℂ] Sup U W}

/-- The map `x ↦ [[x', D x], [0, x]]`, `x' = ± x` for the derivation `D`. It is multiplicative because `D(xy) = x' D(y) + D(x) y`. -/
def mat (h : Ok σ D₀ D₁) : Sup U W →ₐ[ℂ] Matrix (Fin 2) (Fin 2) (Sup U W) :=
  lift (tri ∘ₗ ev.prod (D₀.prod ev)) (tri ∘ₗ (σ • od).prod (D₁.prod od)) (by
    obtain ⟨s, a, b, c, d⟩ := h
    refine ⟨fun u u' => ?_, fun u w => ?_, fun w w' => ?_⟩ <;>
      simp only [LinearMap.comp_apply, LinearMap.prod_apply, Pi.prod, tri_mul, LinearMap.smul_apply, ← map_neg]
    · rw [ev_ev u u', a, ← a, add_comm, a]
    · rw [mul_smul_comm, smul_mul_assoc, ev_od, b, c, smul_mul_assoc, add_comm]
    · refine congrArg tri (Prod.ext ?_ (Prod.ext ?_ ?_))
      · simp only [Prod.fst_neg, smul_mul_smul_comm, s, one_smul, od_od w w']
      · simp only [Prod.snd_neg, Prod.fst_neg, smul_mul_assoc, d w w', d w' w]; abel
      · simp only [Prod.snd_neg, od_od w w'])

/-- **The derivation** with the values `D₀`, `D₁` on the letters. -/
def der (h : Ok σ D₀ D₁) : Module.End ℂ (Sup U W) := Matrix.entryLinearMap ℂ (Sup U W) 0 1 ∘ₗ (mat h).toLinearMap


theorem mat_low (h : Ok σ D₀ D₁) (y : Sup U W) : mat h y 1 0 = 0 ∧ mat h y 1 1 = y := by
  refine ind (C := fun y => mat h y 1 0 = 0 ∧ mat h y 1 1 = y) (fun r => ?_) (fun u => ?_) (fun w => ?_) (fun a b ha hb => ?_) (fun a b ha hb => ?_) y
  · simp [AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  · simp [mat, tri]
  · simp [mat, tri]
  · simp only [] at ha hb; simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
  · simp only [] at ha hb; simp [ha.1, ha.2, hb.1, hb.2]

theorem der_one (h : Ok σ D₀ D₁) (r : ℂ) : der h (algebraMap ℂ _ r) = 0 := by simp [der, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
theorem der_ev (h : Ok σ D₀ D₁) (u) (x : Sup U W) : der h (ev u * x) = ev u * der h x + D₀ u * x := by
  have e : mat h (ev u) = tri (ev u, D₀ u, ev u) := by simp [mat]
  simp only [der, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two, (mat_low h x).2, e]
  simp [tri]
theorem der_od (h : Ok σ D₀ D₁) (w) (x : Sup U W) : der h (od w * x) = σ • (od w * der h x) + D₁ w * x := by
  have e : mat h (od w) = tri (σ • od w, D₁ w, od w) := by simp [mat]
  simp only [der, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two, (mat_low h x).2, e]
  simp [tri]

/-- Induction on products of letters from the left. -/
theorem indl {C : Sup U W → Prop} (c : ∀ r : ℂ, C (algebraMap ℂ _ r)) (m : ∀ (r : ℂ) x, C x → C (r • x)) (e : ∀ u x, C x → C (ev u * x)) (o : ∀ w x, C x → C (od w * x))
    (a : ∀ x y, C x → C y → C (x + y)) (x) : C x := by
  have : ∀ y, C y → C (x * y) := by
    refine ind (C := fun x => ∀ y, C y → C (x * y)) (fun r y hy => ?_) e o (fun x y hx hy z hz => ?_) (fun x y hx hy z hz => ?_) x
    · rw [← Algebra.smul_def]; exact m r y hy
    · rw [mul_assoc]; exact hx _ (hy _ hz)
    · rw [add_mul]; exact a _ _ (hx _ hz) (hy _ hz)
  simpa using this 1 (by simpa using c 1)

/-! ## Contractions with numbers as values, and the product of two fields -/

/-- The contraction with a commuting (anticommuting) letter whose contractions with the letters are the numbers `a` (`b`). -/
def annE (a : U →ₗ[ℂ] ℂ) : Module.End ℂ (Sup U W) := der (σ := 1) (D₀ := Algebra.linearMap ℂ _ ∘ₗ a) (D₁ := 0)
  ⟨by simp, by simp [Algebra.commutes], by simp [Algebra.commutes], by simp, by simp⟩
def annO (b : W →ₗ[ℂ] ℂ) : Module.End ℂ (Sup U W) := der (σ := -1) (D₀ := 0) (D₁ := Algebra.linearMap ℂ _ ∘ₗ b)
  ⟨by simp, by simp, by simp, by simp [Algebra.commutes], by simp [Algebra.commutes]⟩

section
variable (a a' : U →ₗ[ℂ] ℂ) (b b' : W →ₗ[ℂ] ℂ) (u : U) (w : W) (x : Sup U W) (r : ℂ)
@[simp] theorem annE_one : annE a (algebraMap ℂ (Sup U W) r) = 0 := der_one _ _
@[simp] theorem annO_one : annO b (algebraMap ℂ (Sup U W) r) = 0 := der_one _ _
@[simp] theorem annE_ev : annE a (ev u * x) = ev u * annE a x + a u • x := by simp [annE, der_ev, Algebra.smul_def]
@[simp] theorem annE_od : annE a (od w * x) = od w * annE a x := by simp [annE, der_od]
@[simp] theorem annO_ev : annO b (ev u * x) = ev u * annO b x := by simp [annO, der_ev]
@[simp] theorem annO_od : annO b (od w * x) = -(od w * annO b x) + b w • x := by simp [annO, der_od, Algebra.smul_def]

/-- Two operators agree if they agree on numbers and this passes to products with a letter. -/
theorem op_ext {S T : Module.End ℂ (Sup U W)} (h : ∀ r, S (algebraMap ℂ _ r) = T (algebraMap ℂ _ r)) (e : ∀ u x, S x = T x → S (ev u * x) = T (ev u * x))
    (o : ∀ w x, S x = T x → S (od w * x) = T (od w * x)) : S = T :=
  LinearMap.ext fun x => indl (C := fun x => S x = T x) h (fun r x hx => by simp only [map_smul, hx]) e o (fun x y hx hy => by simp only [map_add, hx, hy]) x

theorem ee : annE a * annE a' = (annE a' * annE a : Module.End ℂ (Sup U W)) := op_ext (by simp) (fun u x h => by
  simp only [Module.End.mul_apply, annE_ev, map_add, map_smul] at h ⊢; rw [h]; abel) fun w x h => by simp only [Module.End.mul_apply, annE_od] at h ⊢; rw [h]
theorem eo : annE a * annO b = (annO b * annE a : Module.End ℂ (Sup U W)) := op_ext (by simp) (fun u x h => by
  simp only [Module.End.mul_apply, annE_ev, annO_ev, map_add, map_smul] at h ⊢; rw [h]) fun w x h => by
    simp only [Module.End.mul_apply, annE_od, annO_od, map_add, map_neg, map_smul] at h ⊢; rw [h]
theorem oo : annO b * annO b' = (-(annO b' * annO b) : Module.End ℂ (Sup U W)) := op_ext (by simp) (fun u x h => by
  simp only [Module.End.mul_apply, annO_ev, LinearMap.neg_apply] at h ⊢; rw [h, mul_neg]) fun w x h => by
    simp only [Module.End.mul_apply, annO_od, map_add, map_neg, map_smul, LinearMap.neg_apply] at h ⊢; rw [h]; simp only [mul_neg]; abel
end

def annEL : (U →ₗ[ℂ] ℂ) →ₗ[ℂ] Module.End ℂ (Sup U W) where
  toFun := annE
  map_add' a a' := op_ext (by simp) (fun u x h => by simp only [LinearMap.add_apply, annE_ev] at h ⊢; rw [h, mul_add, add_smul]; abel)
    fun w x h => by simp only [LinearMap.add_apply, annE_od] at h ⊢; rw [h, mul_add]
  map_smul' c a := op_ext (by simp) (fun u x h => by simp only [LinearMap.smul_apply, RingHom.id_apply, annE_ev] at h ⊢; rw [h, mul_smul_comm, smul_add, smul_smul, smul_eq_mul])
    fun w x h => by simp only [LinearMap.smul_apply, RingHom.id_apply, annE_od] at h ⊢; rw [h, mul_smul_comm]
def annOL : (W →ₗ[ℂ] ℂ) →ₗ[ℂ] Module.End ℂ (Sup U W) where
  toFun := annO
  map_add' a a' := op_ext (by simp) (fun u x h => by simp only [LinearMap.add_apply, annO_ev] at h ⊢; rw [h, mul_add])
    fun w x h => by simp only [LinearMap.add_apply, annO_od] at h ⊢; rw [h, mul_add, add_smul]; abel
  map_smul' c a := op_ext (by simp) (fun u x h => by simp only [LinearMap.smul_apply, RingHom.id_apply, annO_ev] at h ⊢; rw [h, mul_smul_comm])
    fun w x h => by simp only [LinearMap.smul_apply, RingHom.id_apply, annO_od] at h ⊢; rw [h, mul_smul_comm, smul_add, smul_smul, smul_eq_mul, smul_neg]

section
variable (a a' : U →ₗ[ℂ] ℂ) (b b' : W →ₗ[ℂ] ℂ) (u u' : U) (w w' : W)

/-- Multiplication by a letter plus a contraction. -/
def opE : Module.End ℂ (Sup U W) := LinearMap.mulLeft ℂ (ev u) + annEL a
def opO : Module.End ℂ (Sup U W) := LinearMap.mulLeft ℂ (od w) + annOL b

theorem opEE (h : a u' = 0) (h' : a' u = 0) : opE a u * opE a' u' = (opE a' u' * opE a u : Module.End ℂ (Sup U W)) := by
  ext x
  have := LinearMap.congr_fun (ee (W := W) a a') x
  simp only [Module.End.mul_apply] at this
  simp only [opE, annEL, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, mul_add, annE_ev, h, h', zero_smul,
    add_zero, this, ← mul_assoc, ev_ev u u']
  abel
theorem opEO : opE a u * opO b w = (opO b w * opE a u : Module.End ℂ (Sup U W)) := by
  ext x
  have := LinearMap.congr_fun (eo a b) x
  simp only [Module.End.mul_apply] at this
  simp only [opE, opO, annEL, annOL, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, mul_add, annE_od, annO_ev,
    this, ← mul_assoc, ev_od u w]
  abel
theorem opOO (h : b w' = 0) (h' : b' w = 0) : opO b w * opO b' w' = (-(opO b' w' * opO b w) : Module.End ℂ (Sup U W)) := by
  ext x
  have := LinearMap.congr_fun (oo (U := U) b b') x
  simp only [Module.End.mul_apply, LinearMap.neg_apply] at this
  simp only [opO, annOL, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.mulLeft_apply, map_add, mul_add, annO_od, h, h',
    zero_smul, add_zero, this, ← mul_assoc, od_od w w', neg_mul]
  abel
end

/-- **Wick's product.** `wick a b A V` is the product of `A` (in the letters of the first copy) and `V` (in those of the second copy): the sum over all
contractions of letters of `A` with letters of `V`, with the numbers `a`, `b`. A letter `l` of `A` acts as multiplication by `l` plus contraction. -/
def wick (a : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) (b : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) : Sup U W →ₐ[ℂ] Module.End ℂ (Sup (U × U) (W × W)) :=
  lift
    { toFun := fun u => opE (a u ∘ₗ .snd ℂ U U) (u, 0)
      map_add' := fun u u' => by
        have e : ((u + u', 0) : U × U) = (u, 0) + (u', 0) := by rw [Prod.mk_add_mk, add_zero]
        ext x; simp only [opE, LinearMap.add_comp, map_add, e, LinearMap.add_apply, LinearMap.mulLeft_apply, add_mul]; abel
      map_smul' := fun r u => by
        have e : ((r • u, 0) : U × U) = r • (u, 0) := by rw [Prod.smul_mk, smul_zero]
        ext x; simp only [opE, LinearMap.smul_comp, map_smul, e, LinearMap.add_apply, LinearMap.mulLeft_apply, smul_mul_assoc, LinearMap.smul_apply, smul_add,
          RingHom.id_apply] }
    { toFun := fun u => opO (b u ∘ₗ .snd ℂ W W) (u, 0)
      map_add' := fun u u' => by
        have e : ((u + u', 0) : W × W) = (u, 0) + (u', 0) := by rw [Prod.mk_add_mk, add_zero]
        ext x; simp only [opO, LinearMap.add_comp, map_add, e, LinearMap.add_apply, LinearMap.mulLeft_apply, add_mul]; abel
      map_smul' := fun r u => by
        have e : ((r • u, 0) : W × W) = r • (u, 0) := by rw [Prod.smul_mk, smul_zero]
        ext x; simp only [opO, LinearMap.smul_comp, map_smul, e, LinearMap.add_apply, LinearMap.mulLeft_apply, smul_mul_assoc, LinearMap.smul_apply, smul_add,
          RingHom.id_apply] }
    ⟨fun u u' => opEE _ _ _ _ (by simp) (by simp), fun u w => opEO _ _ _ _, fun w w' => opOO _ _ _ _ (by simp) (by simp)⟩

end Sup

end LatticeDag.RingSplit.FreeModel
