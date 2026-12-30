import ToVPInput

/-! Scalar heat tests, reflected finite profile equations and contact corrections. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open GoT GoT.Theory ChiralValues
namespace OSInsertion
variable {W L : Type} {n : ℕ}

/-- The only limits involving physical fields are scalar entries against
individual positive-time words and the scalar diagonal of the same test. -/
def HeatTest (T : Theory) (P : ℝ → T.H →L[ℂ] T.H) (A : W → T.H)
    (V : Fin (n+1) → T.L) (x : Fin (n+1) → E4) (z : W → ℂ) : Prop :=
  ∃ h : Fin (n+1) → ℕ → Test, (∀ i, ShrinksTo (atZero (x i)) (h i)) ∧
    ∀ Q, Lift T P Q →
    let X := fun j => insertions T P Q V x (fun i => h i j)
    (∃ c, Tendsto (fun j => ⟪X j,X j⟫_ℂ) atTop (𝓝 c)) ∧
    ∀ a, Tendsto (fun j => ⟪A a,X j⟫_ℂ) atTop (𝓝 (z a))

def Direct (T : Theory) (P : ℝ → T.H →L[ℂ] T.H) (R : OsReflection.Alphabet L)
    (h : List L → ℂ) (A : OsReflection.Word R → T.H) (b : OsReflection.Word R) : Prop :=
  ∃ (m : ℕ) (l : Fin (m+1) → L) (V : Fin (m+1) → T.L)
    (g : (Fin (m+1) → E4) → ℂ) (u : (Fin (m+1) → E4) → ℕ → OsReflection.Word R)
    (C : Set (Fin (m+1) → E4)) (p : (Fin (m+1) → E4) → ℕ → (Fin (m+1) → E4) → ℝ)
    (F : OsReflection.Word R → (Fin (m+1) → E4) → ℂ)
    (Z : ((Fin (m+1) → E4) × (Fin (m+1) → E4)) → ℂ),
    b.val = List.ofFn l ∧ (∀ x, g x ≠ 0 → ∀ i, x i ∈ R.foot (l i)) ∧
    Profiles (OsReflection.kernel R h) b g u C p F Z ∧
    ∀ x, g x ≠ 0 → Function.Injective (fun i => x i 0) →
      HeatTest T P A V x (fun a => F a x)

/-- Each corrected column is a finite linear combination of tested columns. -/
def Columns (K : W → W → ℂ) (G : Set W) : Prop :=
  ∀ b, (fun a => K a b) ∈ Submodule.span ℂ ((fun c a => K a c) '' G)

def DirectClaim : Prop :=
  ∀ {T : Theory} {L : Type} (P : ℝ → T.H →L[ℂ] T.H) (R : OsReflection.Alphabet L)
    (h : List L → ℂ) (A : OsReflection.Word R → T.H) (b : OsReflection.Word R),
    Direct T P R h A b → Entries T P A (OsReflection.kernel R h) b

def FullClaim : Prop :=
  ∀ {T : Theory} {L : Type} (R : OsReflection.Alphabet L) (h : List L → ℂ)
    (S : OsReflection.Space (OsReflection.Word R)),
    OsReflection.Realizes (OsReflection.kernel R h) S →
    letI := S.normed
    letI := S.inner
    ∀ (J : S.H ≃ₗᵢ[ℂ] T.H) (B : T.U.BorelCalculus) (P : ℝ → T.H →L[ℂ] T.H), Matches B P →
    let A := fun w => J (OsReflection.vector S w)
    A (OsReflection.empty R) = (T.Ω : T.H) →
    Columns (OsReflection.kernel R h) (insert (OsReflection.empty R) {b | Direct T P R h A b}) →
    Dense (Submodule.span ℂ (range A) : Set T.H) ∧ EuclideanTotal.Reconstructed T A

#print axioms OSInsertion.HeatTest
#print axioms OSInsertion.Direct
#print axioms OSInsertion.Columns
#print axioms OSInsertion.DirectClaim
#print axioms OSInsertion.FullClaim
end OSInsertion
