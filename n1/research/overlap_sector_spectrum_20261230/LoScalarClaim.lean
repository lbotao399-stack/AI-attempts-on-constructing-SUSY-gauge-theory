import LoOriginClaim

/-!
# Real scalar tests for the small rotation family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory MixedVacuum LorentzCorner LorentzGerm LorentzRaw
namespace LorentzScalar
variable {T : Theory} {W : Type}

/-- Two diagonal real bounds at zero. No vector derivative is specified. -/
def Bounds (P : Words T W) (w : W) : Prop :=
  let k := fun s => (P.kernel (P.mirror w) (P.turn s w)).re
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in 𝓝 0,
    k (s+s) - 2*k s + k 0 ≤ (C * |s|)^2 ∧
    2*k 0 - 2*(⟪P.val w,T.U.lor (boost s) (P.val w)⟫_ℂ).re ≤ (C * |s|)^2

/-- A first-order equality tested only on the original words at the origin. -/
def Match (P : Words T W) (u w : W) : Prop :=
  HasDerivAt (fun s : ℝ => P.kernel (P.mirror u) (P.turn s w) -
    Complex.I * ⟪P.val u,T.U.lor (boost s) (P.val w)⟫_ℂ) 0 0

structure Core (P : Words T W) (D : Set W) : Prop where
  total : Dense ((Submodule.span ℂ (P.val '' D)) : Set T.H)
  positive (w : W) : w ∈ D → Positive P w
  local_turn (w : W) : w ∈ D → ∀ᶠ s : ℝ in 𝓝 0, P.turn s w ∈ D
  bounds (w : W) : w ∈ D → Bounds P w
  test (u w : W) : u ∈ D → w ∈ D → Match P u w

def SmallClaim : Prop :=
  ∀ {T : Theory} {W : Type} {K : ℝ → T.H →L[ℂ] T.H} {P : Words T W} {D : Set W},
    Motions P → Functional P K → Core P D → (∀ w ∈ D, Small P w) ∧ Total P

def ScalarClaim : Prop :=
  ∀ {T : Theory} {W : Type} {K : ℝ → T.H →L[ℂ] T.H} {P : Words T W} {D : Set W},
    Motions P → Functional P K → Core P D →
    ∀ w, IsCompact (P.foot w) → Positive P w → Small P w

def ScalarGroup : Prop :=
  ∀ {T : Theory} {W : Type} {K : ℝ → T.H →L[ℂ] T.H} {P : Words T W} {D : Set W},
    Motions P → Functional P K → Core P D → Heat T K →
    (∀ E, Projection T E → ∀ w, Positive P w → P.odd w = true → E (P.val w) = 0) ∧
    Invariant T ∧ (Seed T → Covariant T → Central T)

#print axioms LorentzScalar.Bounds
#print axioms LorentzScalar.Match
#print axioms LorentzScalar.Core
#print axioms LorentzScalar.SmallClaim
#print axioms LorentzScalar.ScalarClaim
#print axioms LorentzScalar.ScalarGroup
end LorentzScalar
