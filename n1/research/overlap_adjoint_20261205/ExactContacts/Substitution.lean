import ExactContacts.Wick

/-!
# Change of generators

A slot may be replaced by a linear combination of slots. An even
letter may also specialize to a scalar. The sole covariance involved
is the bilinear pullback of the contraction, with no complex conjugation.
-/

noncomputable section
namespace ExactContacts

variable {X Y : Type} {o : X → Bool} {p : Y → Bool} {B : X → X → ℂ}
  {D : Y → Y → ℂ} {φ : FreeAlgebra ℂ X →ₐ[ℂ] FreeAlgebra ℂ Y} {r : X → Y → ℂ}

/-- Two identities on single generators suffice. The second is the
product rule for one row of the pulled-back pairing. -/
structure Substitution (o : X → Bool) (p : Y → Bool) (B : X → X → ℂ)
    (D : Y → Y → ℂ) (φ : FreeAlgebra ℂ X →ₐ[ℂ] FreeAlgebra ℂ Y)
    (r : X → Y → ℂ) : Prop where
  create : ∀ x P, wick p D (φ (FreeAlgebra.ι ℂ x) * P) =
    φ (FreeAlgebra.ι ℂ x) * wick p D P - cut p (r x) (wick p D P)
  evaluate : ∀ x y P, cut p (r x) (φ (FreeAlgebra.ι ℂ y) * P) =
    B x y • P + pass o y • (φ (FreeAlgebra.ι ℂ y) * cut p (r x) P)

theorem Substitution.cut_map (h : Substitution o p B D φ r) (x : X) (P : FreeAlgebra ℂ X) :
    cut p (r x) (φ P) = φ (cut o (B x) P) := by
  induction P using by_letters with
  | one => simp only [map_one, cut_one, map_zero]
  | cons y Q ih =>
    rw [map_mul, h.evaluate, ih, cut_cons, map_add, map_smul, map_smul, map_mul]
  | add P Q hp hq => simp only [map_add, hp, hq]
  | smul c P hp => simp only [map_smul, hp]

theorem Substitution.wick_map (h : Substitution o p B D φ r) (P : FreeAlgebra ℂ X) :
    wick p D (φ P) = φ (wick o B P) := by
  induction P using by_letters with
  | one => simp only [map_one, wick_one]
  | cons x Q ih =>
    rw [map_mul, h.create, ih, h.cut_map, wick_cons, map_sub, map_mul]
  | add P Q hp hq => simp only [map_add, hp, hq]
  | smul c P hp => simp only [map_smul, hp]

variable {I : Type} [Fintype I]

def form (v : I → ℂ) (g : I → Y) : FreeAlgebra ℂ Y :=
  ∑ i, v i • FreeAlgebra.ι ℂ (g i)

def contract (D : Y → Y → ℂ) (v : I → ℂ) (g : I → Y) : Y → ℂ :=
  ∑ i, v i • D (g i)

theorem contract_apply (D : Y → Y → ℂ) (v : I → ℂ) (g : I → Y) (y : Y) :
    contract D v g y = ∑ i, v i * D (g i) y := by
  simp only [contract, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem wick_form (p : Y → Bool) (D : Y → Y → ℂ) (v : I → ℂ) (g : I → Y)
    (P : FreeAlgebra ℂ Y) :
    wick p D (form v g * P) =
      form v g * wick p D P - cut p (contract D v g) (wick p D P) := by
  simp only [form, contract, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
    wick_cons, cut_sum, cut_smul, smul_sub, Finset.sum_sub_distrib]

theorem cut_form (p : Y → Bool) (s : Y → ℂ) (v : I → ℂ) (g : I → Y)
    (c : ℂ) (h : ∀ i, pass p (g i) = c) (P : FreeAlgebra ℂ Y) :
    cut p s (form v g * P) =
      (∑ i, v i * s (g i)) • P + c • (form v g * cut p s P) := by
  simp only [form, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, cut_cons, h,
    smul_add, Finset.sum_add_distrib, Finset.sum_smul, mul_smul, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- Linear changes preserving parity. Different letters can have
different target lists, without a choice of basis of the field space. -/
theorem form_substitution (v : X → I → ℂ) (g : X → I → Y)
    (hp : ∀ y i, p (g y i) = o y)
    (hφ : ∀ x, φ (FreeAlgebra.ι ℂ x) = form (v x) (g x))
    (hB : ∀ x y, B x y = ∑ i, v y i * contract D (v x) (g x) (g y i)) :
    Substitution o p B D φ (fun x => contract D (v x) (g x)) := by
  constructor
  · intro x P; rw [hφ, wick_form]
  · intro x y P
    rw [hφ, hB, cut_form p _ _ _ (pass o y) (fun i => by simp [pass, hp])]

end ExactContacts
