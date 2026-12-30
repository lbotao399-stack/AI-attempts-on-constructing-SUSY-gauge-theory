import Recon.Proof.Ward
/-! The free product with one letter, for general spaces. -/
noncomputable section
open LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel Recon.Free
namespace Recon.FreeP
section gen
variable {U W U' W' : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] [AddCommGroup U'] [Module ℂ U'] [AddCommGroup W'] [Module ℂ W']
@[simp] theorem sub_ev (f : U →ₗ[ℂ] U') (g : W →ₗ[ℂ] W') (u) : sub f g (ev u) = ev (f u) := by simp [sub]
@[simp] theorem sub_od (f : U →ₗ[ℂ] U') (g : W →ₗ[ℂ] W') (u) : sub f g (od u) = od (g u) := by simp [sub]

theorem annE_sub (f : U →ₗ[ℂ] U') (g : W →ₗ[ℂ] W') (a : U' →ₗ[ℂ] ℂ) (x : Sup U W) : annE a (sub f g x) = sub f g (annE (a ∘ₗ f) x) := by
  refine indl (C := fun x => annE a (sub f g x) = sub f g (annE (a ∘ₗ f) x)) ?_ ?_ ?_ ?_ ?_ x
  · intro r; simp [AlgHom.commutes]
  · intro r x h; simp only [map_smul, h]
  · intro u x h; simp only [map_mul, sub_ev, annE_ev, h, map_add, map_smul, LinearMap.comp_apply]
  · intro u x h; simp only [map_mul, sub_od, annE_od, h]
  · intro x y h h'; simp only [map_add, h, h']
theorem annO_sub (f : U →ₗ[ℂ] U') (g : W →ₗ[ℂ] W') (a : W' →ₗ[ℂ] ℂ) (x : Sup U W) : annO a (sub f g x) = sub f g (annO (a ∘ₗ g) x) := by
  refine indl (C := fun x => annO a (sub f g x) = sub f g (annO (a ∘ₗ g) x)) ?_ ?_ ?_ ?_ ?_ x
  · intro r; simp [AlgHom.commutes]
  · intro r x h; simp only [map_smul, h]
  · intro u x h; simp only [map_mul, sub_ev, annO_ev, h]
  · intro u x h; simp only [map_mul, sub_od, annO_od, h, map_add, map_neg, map_smul, LinearMap.comp_apply]
  · intro x y h h'; simp only [map_add, h, h']
theorem annE_zero (x : Sup U W) : annE (0 : U →ₗ[ℂ] ℂ) x = 0 := LinearMap.congr_fun (map_zero (annEL (U := U) (W := W))) x
theorem annO_zero (x : Sup U W) : annO (0 : W →ₗ[ℂ] ℂ) x = 0 := LinearMap.congr_fun (map_zero (annOL (U := U) (W := W))) x
theorem wick_ev (a : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) (b : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (v : U) (y) : wick a b (ev v) y = ev (v, 0) * y + annE (a v ∘ₗ .snd ℂ U U) y := by
  simp [wick, opE, annEL]
theorem wick_od (a : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) (b : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (v : W) (y) : wick a b (od v) y = od (v, 0) * y + annO (b v ∘ₗ .snd ℂ W W) y := by
  simp [wick, opO, annOL]

/-- Copy the letters of `V` into the second factor. -/
abbrev J : Sup U W →ₐ[ℂ] Sup (U × U) (W × W) := sub (.inr ℂ _ _) (.inr ℂ _ _)
theorem annE_J (a : U →ₗ[ℂ] ℂ) (x : Sup U W) : annE (a ∘ₗ .snd ℂ U U) (J x) = J (annE a x) := by
  rw [annE_sub]; rfl
theorem annO_J (a : W →ₗ[ℂ] ℂ) (x : Sup U W) : annO (a ∘ₗ .snd ℂ W W) (J x) = J (annO a x) := by
  rw [annO_sub]; rfl

section one
variable (pE t₀ : U →ₗ[ℂ] U) (pO t₁ : W →ₗ[ℂ] W)
theorem coprod_J (x : Sup U W) : sub (t₀.coprod .id) (t₁.coprod .id) (J x) = x := by
  refine indl (C := fun x => sub (t₀.coprod .id) (t₁.coprod .id) (J x) = x) ?_ ?_ ?_ ?_ ?_ x
  · intro r; simp [AlgHom.commutes]
  · intro r x h; simp only [map_smul, h]
  · intro v x h; simp only [map_mul, h, J, sub_ev]; simp
  · intro v x h; simp only [map_mul, h, J, sub_od]; simp
  · intro x y h h'; simp only [map_add, h, h']
theorem proj_proj (iE : pE ∘ₗ pE = pE) (iO : pO ∘ₗ pO = pO) (x : Sup U W) : sub pE pO (sub pE pO x) = sub pE pO x := by
  refine indl (C := fun x => sub pE pO (sub pE pO x) = sub pE pO x) ?_ ?_ ?_ ?_ ?_ x
  · intro r; simp [AlgHom.commutes]
  · intro r x h; simp only [map_smul, h]
  · intro v x h; simp only [map_mul, h, sub_ev]; rw [show pE (pE v) = pE v from LinearMap.congr_fun iE v]
  · intro v x h; simp only [map_mul, h, sub_od]; rw [show pO (pO v) = pO v from LinearMap.congr_fun iO v]
  · intro x y h h'; simp only [map_add, h, h']
variable {pE pO} (iE : pE ∘ₗ pE = pE) (iO : pO ∘ₗ pO = pO) {x : Sup U W} (hx : sub pE pO x = x)
include hx in
theorem annE_nil {a : U →ₗ[ℂ] ℂ} (h : a ∘ₗ pE = 0) : annE a x = 0 := by rw [← hx, annE_sub, h, annE_zero, map_zero]
include hx in
theorem annO_nil {a : W →ₗ[ℂ] ℂ} (h : a ∘ₗ pO = 0) : annO a x = 0 := by rw [← hx, annO_sub, h, annO_zero, map_zero]
include iE iO hx
theorem annE_fix (a : U →ₗ[ℂ] ℂ) : sub pE pO (annE a x) = annE a x := by
  have : annE a x = sub pE pO (annE (a ∘ₗ pE) x) := by rw [← annE_sub, hx]
  rw [this, proj_proj _ _ iE iO]
theorem annO_fix (a : W →ₗ[ℂ] ℂ) : sub pE pO (annO a x) = annO a x := by
  have : annO a x = sub pE pO (annO (a ∘ₗ pO) x) := by rw [← annO_sub, hx]
  rw [this, proj_proj _ _ iE iO]
variable (a : U →ₗ[ℂ] U →ₗ[ℂ] ℂ) (b : W →ₗ[ℂ] W →ₗ[ℂ] ℂ)

/-- A product of two commuting letters of which only the first contracts. -/
theorem gen_ev (l m : U) (h : pE (t₀ l) = 0) (h' : a m ∘ₗ pE = 0) :
    sub pE pO (sub (t₀.coprod .id) (t₁.coprod .id) (wick a b (ev l * ev m) (J x))) = ev (pE (t₀ m)) * annE (a l) x := by
  rw [mul_app, wick_ev a b m, annE_J, annE_nil hx h', map_zero, add_zero, wick_ev, annE_ev, annE_J]
  have e : (a l ∘ₗ LinearMap.snd ℂ U U) (m, 0) = 0 := by simp
  rw [e, zero_smul, add_zero]
  simp only [map_add, map_mul, sub_ev, coprod_J, LinearMap.coprod_apply, map_zero, add_zero, h, zero_mul, zero_add, annE_fix iE iO hx]
/-- A product of two anticommuting letters of which only the second contracts. -/
theorem gen_od (l m : W) (h : pO (t₁ m) = 0) (h' : b l ∘ₗ pO = 0) :
    sub pE pO (sub (t₀.coprod .id) (t₁.coprod .id) (wick a b (od l * od m) (J x))) = od (pO (t₁ l)) * annO (b m) x := by
  have e : (b l ∘ₗ LinearMap.snd ℂ W W) (m, 0) = 0 := by simp
  rw [mul_app, wick_od a b m, annO_J, wick_od, map_add (annO _), annO_od, annO_J, annO_J, annO_nil hx h', annO_nil (annO_fix iE iO hx _) h', e, zero_smul]
  simp only [map_add, map_mul, map_neg, sub_od, coprod_J, LinearMap.coprod_apply, map_zero, add_zero, h, zero_mul, zero_add, annO_fix iE iO hx, mul_zero, mul_add, neg_zero]
/-- One commuting letter that contracts and two anticommuting letters that remain. -/
theorem gen_K (l : U) (m m' : W) (h : pE (t₀ l) = 0) (h₁ : b m ∘ₗ pO = 0) (h₂ : b m' ∘ₗ pO = 0) :
    sub pE pO (sub (t₀.coprod .id) (t₁.coprod .id) (wick a b (ev l * (od m * od m')) (J x))) = od (pO (t₁ m)) * (od (pO (t₁ m')) * annE (a l) x) := by
  have e : (b m ∘ₗ LinearMap.snd ℂ W W) (m', 0) = 0 := by simp
  rw [mul_app, mul_app, wick_od a b m', annO_J, annO_nil hx h₂, map_zero, add_zero, wick_od, annO_od, annO_J, annO_nil hx h₁, e, zero_smul, map_zero, mul_zero, neg_zero,
    add_zero, add_zero, wick_ev, annE_od, annE_od, annE_J]
  simp only [map_add, map_mul, sub_ev, sub_od, coprod_J, LinearMap.coprod_apply, map_zero, add_zero, h, zero_mul, zero_add, annE_fix iE iO hx]
end one
end gen
end Recon.FreeP
