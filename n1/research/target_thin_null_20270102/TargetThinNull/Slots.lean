import TargetThinNull.Measured

/-! A cell specifies three tests. Its spectator list, quotient map, fitted row and inner and outer subsequences are shared. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : X.R →ₗ[ℂ] V} {σ : V → X.R} {o : Ops V}
  {T : ℕ → Word V → ℂ} {W' : Word V → ℂ} {P : Word V → Prop} {L : List (Word V)}

def slots {B I J : Type} [NormedAddCommGroup B]
    (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (π : X.R →ₗ[ℂ] V) (σ : V → X.R)
    (S : ℕ → Word X.R → ℂ) (o : Ops V) (T : ℕ → Word V → ℂ)
    (W' : Word V → ℂ) (L : List (Word V)) (P : Word V → Prop)
    (u : I → B) (v : J → B) (F : B → SumOf V) (D : SumOf V) (δ κ Q R : ℝ) : Prop :=
  (∀ i, ∃ y, ‖y‖ ≤ δ ∧ testColumn X c β φ ψ S o T σ W' L P (F (u i + y)) κ) ∧
  (∀ j, ∃ y, ‖y‖ ≤ δ ∧ equation X c β φ ψ π σ o W' L P (F (v j + y))) ∧
  (∃ y, ‖y‖ ≤ Q * R ∧
    testColumn X c β φ ψ S o T σ W' L P (D ++ TargetThinQuotient.scale (-1) (F y)) (κ * R))

theorem unit_lower (A : ℕ → Set V) (k : ℕ) (U : Set Space) :
    lower A k U [] := by
  simp [TargetThinQuotient.lower,Inside,LabelsIn,Disjoined]

end
end TargetThinNull

#print axioms TargetThinNull.slots
#print axioms TargetThinNull.unit_lower
