import XuGap.ActualRawPointMultiplet
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
namespace XuGap
variable {H V W τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {S : Superalgebra D}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (A : ActualRawPointMultiplet S V τ)

/-- This kernel equality is the exact augmented faithfulness supplied by the
actual common label map on the selected sector. The common point space is
not inferred merely from an arbitrary quotient. -/
def ActualRawPointMultiplet.commonDesc (p : V →ₗ[ℂ] W)
    (hker : A.null = LinearMap.ker p) : (V ⧸ A.null) →ₗ[ℂ] W :=
  A.null.liftQ p hker.le

@[simp] theorem ActualRawPointMultiplet.commonDesc_mk (p : V →ₗ[ℂ] W)
    (hker : A.null = LinearMap.ker p) (v : V) :
    A.commonDesc p hker (A.null.mkQ v) = p v := rfl

theorem ActualRawPointMultiplet.commonDesc_injective (p : V →ₗ[ℂ] W)
    (hker : A.null = LinearMap.ker p) :
    Function.Injective (A.commonDesc p hker) := by
  exact LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot' A.null p hker)

theorem ActualRawPointMultiplet.commonDesc_surjective (p : V →ₗ[ℂ] W)
    (hker : A.null = LinearMap.ker p) (hsurj : Function.Surjective p) :
    Function.Surjective (A.commonDesc p hker) := by
  intro w
  obtain ⟨v,rfl⟩ := hsurj w
  exact ⟨A.null.mkQ v,rfl⟩

def ActualRawPointMultiplet.commonEquiv (p : V →ₗ[ℂ] W)
    (hker : A.null = LinearMap.ker p) (hsurj : Function.Surjective p) :
    (V ⧸ A.null) ≃ₗ[ℂ] W :=
  LinearEquiv.ofBijective (A.commonDesc p hker)
    ⟨A.commonDesc_injective p hker,A.commonDesc_surjective p hker hsurj⟩

@[simp] theorem ActualRawPointMultiplet.commonEquiv_mk (p : V →ₗ[ℂ] W)
    (hker : A.null = LinearMap.ker p) (hsurj : Function.Surjective p) (v : V) :
    A.commonEquiv p hker hsurj (A.null.mkQ v) = p v := rfl

/-- Kernel equality from equality of actual compact test readings and an
actual common field detector. The same physical map is used on both sides. -/
theorem ActualRawPointMultiplet.commonKernel (p : V →ₗ[ℂ] W)
    (R : τ → Bool → W →ₗ[ℂ] Module.End ℂ D)
    (hread : ∀ f t v, R f t (p v) = A.smear f t v)
    (detect : ∀ w, (∀ f t, R f t w = 0) → w = 0) :
    A.null = LinearMap.ker p := by
  ext v
  rw [A.mem_null,LinearMap.mem_ker]
  constructor
  · intro hv
    exact detect (p v) (fun f t => (hread f t v).trans (hv f t))
  · intro hv f t
    rw [← hread, hv, map_zero]

variable (p : V →ₗ[ℂ] W) (hker : A.null = LinearMap.ker p)
  (hsurj : Function.Surjective p)

theorem ActualRawPointMultiplet.commonEquiv_Q
    (Q : Fin 2 → Module.End ℂ W)
    (hQ : ∀ i v, p (A.Q i v) = Q i (p v))
    (i : Fin 2) (v : V ⧸ A.null) :
    A.commonEquiv p hker hsurj (A.faithful.Q i v) =
      Q i (A.commonEquiv p hker hsurj v) := by
  induction v using Submodule.Quotient.induction_on with
  | _ x =>
    change A.commonEquiv p hker hsurj (A.null.mkQ (A.Q i x)) =
      Q i (A.commonEquiv p hker hsurj (A.null.mkQ x))
    simpa using hQ i x

theorem ActualRawPointMultiplet.commonEquiv_bar
    (Q : Fin 2 → Module.End ℂ W)
    (hQ : ∀ i v, p (A.bar i v) = Q i (p v))
    (i : Fin 2) (v : V ⧸ A.null) :
    A.commonEquiv p hker hsurj (A.faithful.bar i v) =
      Q i (A.commonEquiv p hker hsurj v) := by
  induction v using Submodule.Quotient.induction_on with
  | _ x =>
    change A.commonEquiv p hker hsurj (A.null.mkQ (A.bar i x)) =
      Q i (A.commonEquiv p hker hsurj (A.null.mkQ x))
    simpa using hQ i x

theorem ActualRawPointMultiplet.commonEquiv_deriv
    (Q : Fin 2 → Fin 2 → Module.End ℂ W)
    (hQ : ∀ i j v, p (A.deriv i j v) = Q i j (p v))
    (i j : Fin 2) (v : V ⧸ A.null) :
    A.commonEquiv p hker hsurj (A.faithful.deriv i j v) =
      Q i j (A.commonEquiv p hker hsurj v) := by
  induction v using Submodule.Quotient.induction_on with
  | _ x =>
    change A.commonEquiv p hker hsurj (A.null.mkQ (A.deriv i j x)) =
      Q i j (A.commonEquiv p hker hsurj (A.null.mkQ x))
    simpa using hQ i j x

theorem ActualRawPointMultiplet.commonEquiv_smear
    (R : τ → Bool → W →ₗ[ℂ] Module.End ℂ D)
    (hread : ∀ f t v, R f t (p v) = A.smear f t v)
    (f : τ) (t : Bool) (v : V ⧸ A.null) :
    R f t (A.commonEquiv p hker hsurj v) = A.faithful.smear f t v := by
  induction v using Submodule.Quotient.induction_on with
  | _ x =>
    change R f t (A.commonEquiv p hker hsurj (A.null.mkQ x)) =
      A.smear f t x
    simpa using hread f t x

theorem ActualRawPointMultiplet.commonEquiv_anchors :
    (∀ i j, A.commonEquiv p hker hsurj (A.faithful.J i j) = p (A.J i j)) ∧
    A.commonEquiv p hker hsurj A.faithful.X = p A.X ∧
    A.commonEquiv p hker hsurj A.faithful.Xstar = p A.Xstar ∧
    A.commonEquiv p hker hsurj A.faithful.Bstar = p A.Bstar := by
  exact ⟨fun _ _ => rfl,rfl,rfl,rfl⟩

#print axioms XuGap.ActualRawPointMultiplet.commonDesc_mk
#print axioms XuGap.ActualRawPointMultiplet.commonDesc_injective
#print axioms XuGap.ActualRawPointMultiplet.commonDesc_surjective
#print axioms XuGap.ActualRawPointMultiplet.commonEquiv_mk
#print axioms XuGap.ActualRawPointMultiplet.commonKernel
#print axioms XuGap.ActualRawPointMultiplet.commonEquiv_Q
#print axioms XuGap.ActualRawPointMultiplet.commonEquiv_bar
#print axioms XuGap.ActualRawPointMultiplet.commonEquiv_deriv
#print axioms XuGap.ActualRawPointMultiplet.commonEquiv_smear
#print axioms XuGap.ActualRawPointMultiplet.commonEquiv_anchors
end XuGap
