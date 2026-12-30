import GaLaws

/-!
# Vacuum word invariance, reflection and the charged generating family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

open SectorValue InvariantClosure

def Invariance (T : Theory) (M : Submodule ℂ T.L) (γ : T.L → T.L) : Prop :=
  ∀ l, Allowed T M l → ⟪(T.Ω : T.H),result T (changeLabels T γ l)⟫_ℂ =
    ⟪(T.Ω : T.H),result T l⟫_ℂ

def RawClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {γ : T.L → T.L}, Seed T → Stable T M →
    (∀ V ∈ M, γ (T.star V) = T.star (γ V)) → (Invariance T M γ ↔ Gram T M γ)

structure Charges (T : Theory) (M : Submodule ℂ T.L) {ι : Type}
    (V : ι → T.L) (k : ι → ℤ) (γ : Module.End ℂ T.L) : Prop where
  span : M = Submodule.span ℂ (Set.range V)
  phase : ∀ i, γ (V i) = (Complex.I ^ (k i)) • V i
  parity : ∀ i, T.par (V i) ∈ M
  reflection : ∀ i, T.star (V i) ∈ Submodule.span ℂ {Y | ∃ j, k j = -k i ∧ Y = V j}
  bilinear : T.φ ∈ Submodule.span ℂ {Y | ∃ j, k j = 2 ∧ Y = V j}

def ChargeClaim : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {ι : Type} {V : ι → T.L} {k : ι → ℤ}
    {γ : Module.End ℂ T.L}, Charges T M V k γ → Stable T M ∧ Fourth T M γ ∧
    (∀ X ∈ M, γ (T.star X) = T.star (γ X)) ∧ T.φ ∈ M ∧ γ T.φ = -T.φ

def Target : Prop :=
  ∀ {T : Theory} {M : Submodule ℂ T.L} {ι : Type} {V : ι → T.L} {k : ι → ℤ}
    {γ : Module.End ℂ T.L}, Seed T → Graded T → Charges T M V k γ → Total T M →
    Invariance T M γ → EnergyBound T →
    ∃ (G : T.H ≃ₗᵢ[ℂ] T.H) (E : T.H → T.U.smooth)
      (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)),
      Implements T M γ G ∧ Projection T E ∧ Values T E z ∧
      G (T.Ω : T.H) = T.Ω ∧ (∀ v, G (G (G (G v))) = v) ∧
      (∀ x v, G (T.U.trans x v) = T.U.trans x (G v)) ∧
      (∀ v, G (E v) = (E (G v) : T.H)) ∧
      (∀ B, (Single T (act T G B) ↔ Single T B) ∧ (WOT T E (act T G B) ↔ WOT T E B) ∧
        ⟪(T.Ω : T.H),act T G B T.Ω⟫_ℂ = ⟪(T.Ω : T.H),B T.Ω⟫_ℂ) ∧
      (∀ W ∈ M, act T G (z W) = z (γ W)) ∧
      act T G (z T.φ) = -z T.φ ∧
      (∀ n : ℕ, act T G (z T.φ ^ n) = ((-1 : ℂ) ^ n) • (z T.φ ^ n)) ∧
      (∀ n : ℕ, Odd n → ⟪(T.Ω : T.H),(z T.φ ^ n) T.Ω⟫_ℂ = 0) ∧
      (z T.φ ≠ 0 → Fixed T (z T.φ T.Ω) ∧ z T.φ T.Ω ≠ 0 ∧
        G (z T.φ T.Ω) = -z T.φ T.Ω ∧ ⟪(T.Ω : T.H),z T.φ T.Ω⟫_ℂ = 0 ∧
        ¬ SpacetimeMixing.Unique T.U T.Ω)

#print axioms SectorSymmetry.Invariance
#print axioms SectorSymmetry.RawClaim
#print axioms SectorSymmetry.Charges
#print axioms SectorSymmetry.ChargeClaim
#print axioms SectorSymmetry.Target
end SectorSymmetry
