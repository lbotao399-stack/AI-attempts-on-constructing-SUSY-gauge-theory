import ToVSClaim
import OsSpaceClaim

/-! Ordered scalar tests in the positive-time reflection quotient.
Only heat propagation for nonnegative times enters the tests. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Theory ChiralValues
namespace OSInsertion
variable {W : Type} {T : Theory} {n : ℕ}

def Matches (B : T.U.BorelCalculus) (P : ℝ → T.H →L[ℂ] T.H) : Prop :=
  ∀ t : ℝ, 0 ≤ t → P t = B.read (heat t)

def Lift (T : Theory) (P : ℝ → T.H →L[ℂ] T.H)
    (Q : ℝ → Module.End ℂ T.U.smooth) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ v, (Q t v : T.H) = P t (v : T.H)

def insertions (T : Theory) (P : ℝ → T.H →L[ℂ] T.H) (Q : ℝ → Module.End ℂ T.U.smooth)
    (V : Fin (n+1) → T.L) (x : Fin (n+1) → E4) (h : Fin (n+1) → Test) : T.H :=
  P (x (order x 0) 0) ((∑ a : Fin (n+1) → Bool, grade (order x) a •
    (List.ofFn fun i : Fin (n+1) =>
      T.field (piece T (a (order x i)) (V (order x i))) (h (order x i)) * Q (gap x i)).prod)
        T.Ω : T.H)

/-- Test only individual reflected words against the regularized insertion.
Two independent cutoff indices occur in the scalar Gram limit. -/
def PointData (T : Theory) (P : ℝ → T.H →L[ℂ] T.H) (A : W → T.H) (K : W → W → ℂ)
    (V : Fin (n+1) → T.L) (x : Fin (n+1) → E4) (u : ℕ → W) : Prop :=
  EuclideanTotal.Positive x ∧
  (∃ z, Tendsto (fun jk : ℕ × ℕ => K (u jk.1) (u jk.2)) atTop (𝓝 z)) ∧
  ∃ h : Fin (n+1) → ℕ → Test, (∀ i, ShrinksTo (atZero (x i)) (h i)) ∧
    ∀ Q, Lift T P Q →
    let X := fun j => insertions T P Q V x (fun i => h i j)
    (∃ C : ℝ, ∀ j, ‖X j‖ ≤ C) ∧
    ∀ a, Tendsto (fun j => ⟪A a,X j⟫_ℂ - K a (u j)) atTop (𝓝 0)

/-- Scalar smearing, tested on individual atoms before taking either vector limit. -/
def Smearing {X : Type} [MeasureSpace X]
    (K : W → W → ℂ) (b : W) (g : X → ℂ) (u : X → ℕ → W) : Prop :=
  (∃ G : X → ℝ, Integrable G ∧
    ∀ᵐ x, ∀ j, ‖g x‖ * √((K (u x j) (u x j)).re) ≤ G x) ∧
  ∀ a, (∀ j, AEStronglyMeasurable (fun x => g x * K a (u x j)) volume) ∧
    Tendsto (fun j => ∫ x, g x * K a (u x j)) atTop (𝓝 (K a b))

def Entries (T : Theory) (P : ℝ → T.H →L[ℂ] T.H) (A : W → T.H) (K : W → W → ℂ)
    (b : W) : Prop :=
  ∃ (m : ℕ) (V : Fin (m+1) → T.L) (g : (Fin (m+1) → E4) → ℂ)
    (u : (Fin (m+1) → E4) → ℕ → W), Smearing K b g u ∧
      ∀ᵐ x, g x ≠ 0 → PointData T P A K V x (u x)

/-- A seminorm test on finitely supported coefficients allows contact classes
to be approximated by linear combinations of the separated words. -/
def Covers (K : W → W → ℂ) (G : Set W) : Prop :=
  ∀ b, ∀ ε : ℝ, 0 < ε → ∃ c ∈ Submodule.span ℂ (OsReflection.atom '' G),
    (OsReflection.form K (OsReflection.atom b - c) (OsReflection.atom b - c)).re < ε^2

#print axioms OSInsertion.Matches
#print axioms OSInsertion.Lift
#print axioms OSInsertion.insertions
#print axioms OSInsertion.PointData
#print axioms OSInsertion.Smearing
#print axioms OSInsertion.Entries
#print axioms OSInsertion.Covers
end OSInsertion
