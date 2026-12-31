import ChargeLimit.FieldDescent

/-! The local field axioms as scalar identities with two arbitrary
spectator words, using only the given moment list. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical

structure FieldNumbers (m : Word → ℂ) : Prop where
  unit : m [] = 1
  positive : Positive (entry m)
  linear : ∀ l (z : ℂ) f g u v,
    entry m u ((l,z • f+g)::v) = z * entry m u ((l,f)::v) + entry m u ((l,g)::v)
  tempered : ∀ l u v, Continuous fun f => entry m u ((l,f)::v)
  local_ : ∀ l r (f g : Test), (∀ x ∈ tsupport f, ∀ y ∈ tsupport g,
    lorentzForm (x-y) (x-y) < 0) → ∀ u v,
    entry m u ((l,f)::(r,g)::v) =
      (open Classical in if l.fermionic ∧ r.fermionic then -1 else 1 : ℂ) *
        entry m u ((r,g)::(l,f)::v)
  antisymmetric : ∀ ρ σ α f u v, entry m u ((.strength ρ σ α,f)::v) =
    -entry m u ((.strength σ ρ α,f)::v)

namespace Space
variable {m : Word → ℂ} (R : Space (entry m))

lemma end_ext {A B : Module.End ℂ R.domain} (h : ∀ u v,
    ⟪(R.product u:R.H),(A (R.product v):R.H)⟫_ℂ =
    ⟪(R.product u:R.H),(B (R.product v):R.H)⟫_ℂ) : A = B := by
  apply LinearMap.ext
  intro v
  obtain ⟨v,rfl⟩ := R.onto v
  apply Subtype.ext
  apply R.dense.eq_of_inner_right ℂ
  exact fun u => extends_pair (A:=R.embed) (B:=R.domain.subtype.comp (A.comp R.vector))
    (C:=R.embed) (D:=R.domain.subtype.comp (B.comp R.vector))
    (fun w t => by specialize h w t; rw [R.product_eq,R.product_eq] at h; exact h) u v

lemma scalar (u v : Word) : ⟪(R.product u:R.H),(R.product v:R.H)⟫_ℂ = entry m u v := by
  rw [product_eq,product_eq,vector_val,vector_val,R.pairing,gram_ket]

lemma prepend_word (l : Paper.Field) (f : Test) (v : Word) :
    R.field l f (R.product v) = R.product ((l,f)::v) := rfl

variable (h : FieldNumbers m)
include h

lemma linear (l : Paper.Field) (z : ℂ) (f g : Test) :
    R.field l (z • f + g) = z • R.field l f + R.field l g := by
  apply R.end_ext
  intro u v
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul,
    inner_add_right,inner_smul_right,prepend_word,scalar,h.linear]

lemma antisymmetric (ρ σ α : Fin 4) (f : Test) :
    R.field (.strength ρ σ α) f = -R.field (.strength σ ρ α) f := by
  apply R.end_ext
  intro u v
  rw [LinearMap.neg_apply,Submodule.coe_neg,inner_neg_right,prepend_word,prepend_word,
    scalar,scalar,h.antisymmetric]

open Classical in
lemma local_ (l r : Paper.Field) {f g : Test} (hs : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g,
    lorentzForm (x-y) (x-y) < 0) :
    R.field l f * R.field r g =
      (if l.fermionic ∧ r.fermionic then -1 else 1 : ℂ) • (R.field r g * R.field l f) := by
  apply R.end_ext
  intro u v
  simp only [LinearMap.smul_apply,Module.End.mul_apply,Submodule.coe_smul,inner_smul_right,
    prepend_word,scalar,h.local_ l r f g hs]

lemma tempered (l : Paper.Field) (u v : R.domain) :
    Continuous fun f => ⟪(u:R.H),(R.field l f v:R.H)⟫_ℂ := by
  obtain ⟨u,rfl⟩ := R.onto u
  obtain ⟨v,rfl⟩ := R.onto v
  induction u using atom_induction with
  | hz => simp; exact continuous_const
  | ha a b h₁ h₂ =>
    simp only [map_add,Submodule.coe_add,inner_add_left]
    exact h₁.add h₂
  | hs z w =>
    simp only [map_smul,Submodule.coe_smul,inner_smul_left]
    apply continuous_const.mul
    induction v using atom_induction with
    | hz => simp; exact continuous_const
    | ha a b h₁ h₂ =>
      simp only [map_add,Submodule.coe_add,inner_add_right]
      exact h₁.add h₂
    | hs t y =>
      simp only [map_smul,Submodule.coe_smul,inner_smul_right,field_ket,vector_val,R.pairing,
        gram_ket]
      exact continuous_const.mul (h.tempered l w y)

end Space
end ChargeLimit.GNS
