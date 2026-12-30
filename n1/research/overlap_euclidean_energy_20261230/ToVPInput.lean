import ToVIInput

/-! Positive unit-mass real test profiles and their finite scalar matrix entries. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open GoT GoT.Theory ChiralValues
namespace OSInsertion
variable {X W : Type} [MeasureSpace X] [MetricSpace X]

structure Bump (C : Set X) (p : X → ℝ) : Prop where
  cont : Continuous p
  pos : ∀ y, 0 ≤ p y
  supp : Function.support p ⊆ C
  unit : ∫ y, p y = 1

structure Localized {ι : Type} [Preorder ι] (C : Set X) (x : X) (p : ι → X → ℝ) : Prop where
  at_point : x ∈ C
  bump : ∀ i, Bump C (p i)
  shrink : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y, p i y ≠ 0 → dist y x < ε

def average (p : X → ℝ) (f : X → ℂ) : ℂ := ∫ y, p y • f y

def double (p : ℕ → X → ℝ) (jk : ℕ × ℕ) (xy : X × X) : ℝ :=
  p jk.1 xy.1 * p jk.2 xy.2

/-- All matrix identities here are finite-scale equalities. The domain C is a compact
set of configurations, away from multi-point collisions. -/
structure Profiles (K : W → W → ℂ) (b : W) (g : X → ℂ) (u : X → ℕ → W)
    (C : Set X) (p : X → ℕ → X → ℝ) (F : W → X → ℂ) (Z : X × X → ℂ) : Prop where
  compact : IsCompact C
  weight : Continuous g
  support : Function.support g ⊆ C
  joint : ∀ j, Continuous (fun xy : X × X => p xy.1 j xy.2)
  localize : ∀ x, g x ≠ 0 → Localized C x (p x)
  entry : ∀ a, ContinuousOn (F a) C
  pair : ContinuousOn Z (C ×ˢ C)
  original : ∀ a, K a b = ∫ x, g x * F a x
  one : ∀ a x, g x ≠ 0 → ∀ j, K a (u x j) = average (p x j) (F a)
  two : ∀ x, g x ≠ 0 → ∀ jk : ℕ × ℕ,
    K (u x jk.1) (u x jk.2) = average (double (p x) jk) Z

#print axioms OSInsertion.Bump
#print axioms OSInsertion.Localized
#print axioms OSInsertion.average
#print axioms OSInsertion.double
#print axioms OSInsertion.Profiles
end OSInsertion
