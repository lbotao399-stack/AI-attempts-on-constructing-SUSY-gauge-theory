import Recon.Stmt.Free
/-! The odd derivations and the free product: the node `Ward`. -/
noncomputable section
open LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
namespace Recon.FreeP
section gen
variable {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

theorem okg (h₀ : U →ₗ[ℂ] W) (h₁ : W →ₗ[ℂ] U) : Ok (-1) (od ∘ₗ h₀ : U →ₗ[ℂ] Sup U W) (ev ∘ₗ h₁) :=
  ⟨by norm_num, fun _ _ => (ev_od _ _).symm, fun _ _ => by simpa using od_od _ _, fun _ _ => ev_ev _ _, fun _ _ => by simpa using ev_od _ _⟩
/-- The odd derivation with linear values. -/
def dd (h₀ : U →ₗ[ℂ] W) (h₁ : W →ₗ[ℂ] U) : Module.End ℂ (Sup U W) := der (okg h₀ h₁)
variable (h₀ : U →ₗ[ℂ] W) (h₁ : W →ₗ[ℂ] U)
@[simp] theorem dd_one (r : ℂ) : dd h₀ h₁ (algebraMap ℂ _ r) = 0 := der_one _ _
@[simp] theorem dd_ev (u) (x : Sup U W) : dd h₀ h₁ (ev u * x) = ev u * dd h₀ h₁ x + od (h₀ u) * x := by simp [dd, der_ev]
@[simp] theorem dd_od (w) (x : Sup U W) : dd h₀ h₁ (od w * x) = -(od w * dd h₀ h₁ x) + ev (h₁ w) * x := by simp [dd, der_od]

theorem dd_annE (a : U →ₗ[ℂ] ℂ) : dd h₀ h₁ * annE a = annE a * dd h₀ h₁ - annO (a ∘ₗ h₁) := op_ext (by simp)
  (fun u x h => by
    simp only [Module.End.mul_apply, LinearMap.sub_apply, annE_ev, dd_ev, map_add, map_smul, annE_od, annO_ev] at h ⊢
    rw [h]; simp only [mul_sub]; abel)
  (fun w x h => by
    simp only [Module.End.mul_apply, LinearMap.sub_apply, annE_ev, dd_od, map_add, map_neg, map_smul, annE_od, annO_od, LinearMap.comp_apply] at h ⊢
    rw [h]; simp only [mul_sub]; abel)
theorem dd_annO (b : W →ₗ[ℂ] ℂ) : dd h₀ h₁ * annO b = annE (b ∘ₗ h₀) - annO b * dd h₀ h₁ := op_ext (by simp)
  (fun u x h => by
    simp only [Module.End.mul_apply, LinearMap.sub_apply, annE_ev, dd_ev, map_add, map_smul, annO_od, annO_ev, LinearMap.comp_apply] at h ⊢
    rw [h]; simp only [mul_sub]; abel)
  (fun w x h => by
    simp only [Module.End.mul_apply, LinearMap.sub_apply, annO_ev, dd_od, map_add, map_neg, map_smul, annE_od, annO_od, LinearMap.comp_apply] at h ⊢
    rw [h]; simp only [mul_sub]; abel)

theorem mul_app {B : Type} [Ring B] [Algebra ℂ B] (S : B →ₐ[ℂ] Module.End ℂ (Sup (U × U) (W × W))) (x y : B) (v) : S (x * y) v = S x (S y v) := by
  rw [map_mul]; rfl

theorem dd_wick (a : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) (b : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (c1 : ∀ u w, b (h₀ u) w = -a u (h₁ w)) (c2 : ∀ w u, a (h₁ w) u = b w (h₀ u)) (A : Sup U W) :
    ∀ x, dd (h₀.prodMap h₀) (h₁.prodMap h₁) (wick a b A x) = wick a b (dd h₀ h₁ A) x + wick a b (sub .id (-.id) A) (dd (h₀.prodMap h₀) (h₁.prodMap h₁) x) := by
  refine indl (C := fun A => ∀ x, dd (h₀.prodMap h₀) (h₁.prodMap h₁) (wick a b A x) =
    wick a b (dd h₀ h₁ A) x + wick a b (sub .id (-.id) A) (dd (h₀.prodMap h₀) (h₁.prodMap h₁) x)) ?_ ?_ ?_ ?_ ?_ A
  · intro r x; simp [AlgHom.commutes, Module.algebraMap_end_apply]
  · intro r A h x; simp only [map_smul, LinearMap.smul_apply, h, smul_add]
  · intro u A h x
    have e := LinearMap.congr_fun (dd_annE (h₀.prodMap h₀) (h₁.prodMap h₁) (a u ∘ₗ .snd ℂ U U)) (wick a b A x)
    have f : (a u ∘ₗ .snd ℂ U U) ∘ₗ h₁.prodMap h₁ = -(b (h₀ u) ∘ₗ .snd ℂ W W) := by ext w <;> simp [c1]
    rw [f] at e
    have g : annO (U := U × U) (-(b (h₀ u) ∘ₗ .snd ℂ W W)) = -annO (b (h₀ u) ∘ₗ .snd ℂ W W) := map_neg annOL _
    rw [g] at e
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply, sub_neg_eq_add, LinearMap.add_apply] at e
    have k (v : U) (y) : wick a b (ev v) y = ev (v, 0) * y + annE (a v ∘ₗ .snd ℂ U U) y := by simp [wick, opE, annEL]
    have k' (v : W) (y) : wick a b (od v) y = od (v, 0) * y + annO (b v ∘ₗ .snd ℂ W W) y := by simp [wick, opO, annOL]
    have s : sub (.id : U →ₗ[ℂ] U) (-.id : W →ₗ[ℂ] W) (ev u) = ev u := by simp [sub]
    rw [dd_ev, map_add (wick a b), LinearMap.add_apply, map_mul (sub _ _), s]
    simp only [mul_app, k, k', map_add, dd_ev, e, h, LinearMap.prodMap_apply, map_zero, mul_add]
    abel
  · intro w A h x
    have e := LinearMap.congr_fun (dd_annO (h₀.prodMap h₀) (h₁.prodMap h₁) (b w ∘ₗ .snd ℂ W W)) (wick a b A x)
    have f : (b w ∘ₗ .snd ℂ W W) ∘ₗ h₀.prodMap h₀ = a (h₁ w) ∘ₗ .snd ℂ U U := by ext u <;> simp [c2]
    rw [f] at e
    simp only [Module.End.mul_apply, LinearMap.sub_apply] at e
    have k (v : U) (y) : wick a b (ev v) y = ev (v, 0) * y + annE (a v ∘ₗ .snd ℂ U U) y := by simp [wick, opE, annEL]
    have k' (v : W) (y) : wick a b (od v) y = od (v, 0) * y + annO (b v ∘ₗ .snd ℂ W W) y := by simp [wick, opO, annOL]
    have s : sub (.id : U →ₗ[ℂ] U) (-.id : W →ₗ[ℂ] W) (od w) = -od w := by simp [sub]
    rw [dd_od, map_add (wick a b), LinearMap.add_apply, map_mul (sub _ _), s, map_neg (wick a b)]
    simp only [neg_mul, map_neg, LinearMap.neg_apply, mul_app, k, k', map_add, dd_od, e, h, LinearMap.prodMap_apply, map_zero, mul_add]
    abel
  · intro A B h h' x; simp only [map_add, LinearMap.add_apply, h, h']; abel

/-- A substitution that respects the maps carries one derivation to the other. -/
theorem sub_dd {U' W' : Type} [AddCommGroup U'] [Module ℂ U'] [AddCommGroup W'] [Module ℂ W'] (k₀ : U' →ₗ[ℂ] W') (k₁ : W' →ₗ[ℂ] U')
    (f : U →ₗ[ℂ] U') (g : W →ₗ[ℂ] W') (e₀ : ∀ u, g (h₀ u) = k₀ (f u)) (e₁ : ∀ w, f (h₁ w) = k₁ (g w)) (x : Sup U W) :
    sub f g (dd h₀ h₁ x) = dd k₀ k₁ (sub f g x) := by
  have se (u) : sub f g (ev u) = ev (f u) := by simp [sub]
  have so (u) : sub f g (od u) = od (g u) := by simp [sub]
  refine indl (C := fun x => sub f g (dd h₀ h₁ x) = dd k₀ k₁ (sub f g x)) ?_ ?_ ?_ ?_ ?_ x
  · intro r; simp [AlgHom.commutes]
  · intro r x h; simp only [map_smul, h]
  · intro u x h; simp only [dd_ev, map_add, map_mul, se, so, h, e₀]
  · intro u x h; simp only [dd_od, map_add, map_mul, map_neg, se, so, h, e₁]
  · intro x y h h'; simp only [map_add, h, h']
end gen

theorem ope_eq (n u A V) : ∃ t : Spin, ope n u A V = sub ((cw (.prodMap (.mulLeft ℂ t) (.mulLeft ℂ t))).coprod .id) ((cw (.prodMap (.mulLeft ℂ t) (.mulLeft ℂ t))).coprod .id)
    (wick (-pair 1 u) (pair (-1) u) A (sub (.inr ℂ _ _) (.inr ℂ _ _) V)) := ⟨_, rfl⟩

theorem ward : Recon.Free.Ward := by
  intro n u A V
  let h₀ := m₁ (μb 0); let h₁ := m₂ (μb 0)
  have q (x : Alg) : Qb 0 x = dd h₀ h₁ x := rfl
  have fm (p : Spin) : FreeModel.flip (μb 0 * p) = μb 0 * FreeModel.flip p := by rw [map_mul]; congr 1; simp [FreeModel.flip, μb]
  have p1 (l : Lett) (c) : h₀ l c = (μb 0 * (l c).1, 0) := rfl
  have p2 (l : Lett) (c) : h₁ l c = (0, μb 0 * (l c).2) := rfl
  have pr (ε : ℂ) (l l' : Lett) : pair ε u l l' = ∑ c, prop u ((l c).1 * FreeModel.flip (l' c).2 + ε • ((l c).2 * FreeModel.flip (l' c).1)) := rfl
  have c1 (l w : Lett) : pair (-1) u (h₀ l) w = -(-pair 1 u) l (h₁ w) := by
    simp only [LinearMap.neg_apply, neg_neg, pr, p1, p2, fm, map_zero, mul_zero, zero_mul, smul_zero, add_zero, mul_assoc, mul_left_comm]
  have c2 (w l : Lett) : (-pair 1 u) (h₁ w) l = pair (-1) u w (h₀ l) := by
    simp only [LinearMap.neg_apply, pr, p1, p2, fm, map_zero, mul_zero, zero_mul, smul_zero, zero_add, mul_assoc, mul_left_comm, one_smul, neg_smul, map_neg,
      Finset.sum_neg_distrib]
  let t : Spin := ∑ k ∈ Finset.range (n + 1), MvPolynomial.C ((k.factorial : ℂ)⁻¹) * (∑ α, (.C (z u α) * μ α * μb 1 + .C (y u α) * μ α * μb 0)) ^ k
  let c : Lett × Lett →ₗ[ℂ] Lett := (cw (.prodMap (.mulLeft ℂ t) (.mulLeft ℂ t))).coprod .id
  have o (A V : Alg) : ope n u A V = sub c c (wick (-pair 1 u) (pair (-1) u) A (sub (.inr ℂ _ _) (.inr ℂ _ _) V)) := rfl
  simp only [q, o]
  have i := sub_dd h₀ h₁ (h₀.prodMap h₀) (h₁.prodMap h₁) (.inr ℂ _ _) (.inr ℂ _ _) (fun u => by simp) (fun u => by simp) V
  rw [← sub_dd (h₀.prodMap h₀) (h₁.prodMap h₁) h₀ h₁ c c, dd_wick h₀ h₁ _ _ c1 c2, i, map_add]
  · rfl
  · rintro ⟨l, l'⟩; funext c'
    refine Prod.ext (?_ : t * (μb 0 * (l c').1) + μb 0 * (l' c').1 = μb 0 * (t * (l c').1 + (l' c').1)) (?_ : t * 0 + 0 = (0 : Spin)) <;> ring
  · rintro ⟨l, l'⟩; funext c'
    refine Prod.ext (?_ : t * 0 + 0 = (0 : Spin)) (?_ : t * (μb 0 * (l c').2) + μb 0 * (l' c').2 = μb 0 * (t * (l c').2 + (l' c').2)) <;> ring
end Recon.FreeP
theorem Recon.Free.ward : Recon.Free.Ward := Recon.FreeP.ward
