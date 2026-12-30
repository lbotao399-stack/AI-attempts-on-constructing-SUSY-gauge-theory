import ToVPClaim

/-! Finite tests use only ordinary compact GoT smears. No sequence or limit
is supplied by the model, either for the reflected or for the real smears. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open GoT GoT.Theory ChiralValues
namespace OSInsertion
variable {n : ℕ} {W L : Type}

def tensor (h : Fin n → Test) (y : Fin n → E4) : ℝ := ∏ i, (h i (y i)).re

def Ordinary (C : Set (Fin n → E4)) (h : Fin n → Test) : Prop :=
  (∀ i, HasCompactSupport (h i) ∧ (∀ y, 0 ≤ (h i y).re ∧ (h i y).im = 0) ∧
    ∫ y, h i y = 1) ∧ Function.support (tensor h) ⊆ C

/-- The scalar kernel equations tested at finite positive-time smears. -/
structure EuclideanTests (K : W → W → ℂ) (b : W) (g : (Fin n → E4) → ℂ)
    (U : (Fin n → Test) → W) (C : Set (Fin n → E4)) (F : W → (Fin n → E4) → ℂ)
    (Z : ((Fin n → E4) × (Fin n → E4)) → ℂ) : Prop where
  compact : IsCompact C
  weight : Continuous g
  inside : tsupport g ⊆ interior C
  entry : ∀ a, ContinuousOn (F a) C
  pair : ContinuousOn Z (C ×ˢ C)
  original : ∀ a, K a b = ∫ x, g x * F a x
  one : ∀ a f, Ordinary C f → K a (U f) = average (tensor f) (F a)
  two : ∀ f f', Ordinary C f → Ordinary C f' →
    K (U f) (U f') = average (fun y => tensor f y.1 * tensor f' y.2) Z

/-- Finite real smears of the heat expression and its diagonal. Only the
center values of the atom entries need to match the Euclidean kernel. -/
def RealTests (T : Theory) (P : ℝ → T.H →L[ℂ] T.H) (A : W → T.H)
    (V : Fin (n+1) → T.L) (x : Fin (n+1) → E4) (z : W → ℂ) : Prop :=
  ∃ (C : Set (Fin (n+1) → E4)) (F : W → (Fin (n+1) → E4) → ℂ)
    (Z : ((Fin (n+1) → E4) × (Fin (n+1) → E4)) → ℂ),
    IsCompact C ∧ (atZero ∘ x) ∈ interior C ∧
    (∀ a, ContinuousOn (F a) C ∧ F a (atZero ∘ x) = z a) ∧ ContinuousOn Z (C ×ˢ C) ∧
    ∀ Q, Lift T P Q → ∀ h, Ordinary C h →
      let X := insertions T P Q V x h
      (∀ a, ⟪A a,X⟫_ℂ = average (tensor h) (F a)) ∧
      ⟪X,X⟫_ℂ = average (fun y => tensor h y.1 * tensor h y.2) Z

def Tested (T : Theory) (P : ℝ → T.H →L[ℂ] T.H) (R : OsReflection.Alphabet L)
    (h : List L → ℂ) (A : OsReflection.Word R → T.H) (b : OsReflection.Word R) : Prop :=
  ∃ (m : ℕ) (l : Fin (m+1) → L) (V : Fin (m+1) → T.L)
    (g : (Fin (m+1) → E4) → ℂ) (U : (Fin (m+1) → Test) → OsReflection.Word R)
    (C : Set (Fin (m+1) → E4)) (F : OsReflection.Word R → (Fin (m+1) → E4) → ℂ)
    (Z : ((Fin (m+1) → E4) × (Fin (m+1) → E4)) → ℂ),
    b.val = List.ofFn l ∧ (∀ x, g x ≠ 0 → ∀ i, x i ∈ R.foot (l i)) ∧
    EuclideanTests (OsReflection.kernel R h) b g U C F Z ∧
    ∀ x, g x ≠ 0 → Function.Injective (fun i => x i 0) →
      RealTests T P A V x (fun a => F a x)

#print axioms OSInsertion.tensor
#print axioms OSInsertion.Ordinary
#print axioms OSInsertion.EuclideanTests
#print axioms OSInsertion.RealTests
#print axioms OSInsertion.Tested
end OSInsertion
