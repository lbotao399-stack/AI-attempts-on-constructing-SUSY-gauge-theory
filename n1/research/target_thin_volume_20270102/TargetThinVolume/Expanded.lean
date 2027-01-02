import TargetThinVolume.Rooted

/-! A test with the original cutoff-dependent unnormalized series, retaining the scale and the number of slots as parameters. -/

namespace TargetThinVolume
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V} {σ : V → X.R}
  {o : Ops V} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
  {T : ℕ → Word V → ℂ} {W' : Word V → ℂ} {D : SumOf V}
open TargetReconstruction.Cells TargetReconstruction.Cells.Board
variable {H : ℕ} [NeZero H] {A : Type} [Finite A]
  {tag : A → Bool} {turn : Fin 4 → A → A} {x y : A}
  {P : (Index → A) → SumOf X.R} {i : ℕ} {κ : ℝ}
open TargetThinQuotient
variable {k l : ℕ} {w F B r U b : ℝ} {x₀ M : ℕ → ℝ}
def expansion (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ) (o : Ops V) (T : ℕ → Word V → ℂ)
    (σ : V → X.R) (D : SumOf V) (i k l : ℕ)
    (w ρ r R U b : ℝ) : Prop :=
  ∃ (H : ℕ) (_ : NeZero H) (A : Type) (_ : Finite A)
      (tag : A → Bool) (turn : Fin 4 → A → A) (x y : A)
      (P : (Index → A) → SumOf X.R),
    tag x = true ∧ tag y = false ∧
    (∀ a, Tiling H (kind tag) a → ∀ t ∈ P a, Separate (p (ψ i)) t.2) ∧
    positions o (p (ψ i)) (T i) H tag turn (fun a => ‖applySum (S (ψ i)) (P a)‖) ∧
    (∀ a, Tiling H (kind tag) a → (∀ j, tag (a j) = false) → P a = [(1,[])]) ∧
    (∀ a, Tiling H (kind tag) a → (∀ j, tag (a j) = true) →
      ∃ᶠ n in atTop, series (Cell H) k l w ρ r R U b (vacuum (N (ψ i) (φ n)) (β (ψ i) (φ n)) c)
        (integral X c β (ψ i) (φ n) (P a))) ∧
    ‖applySum (S (ψ i)) (P (pair H turn x y))‖ =
      ‖applySum (S (ψ i)) (gram X σ D)‖


theorem place {ρ R : ℝ}
    (f : ∀ H [NeZero H] (Z v : ℂ), series (Cell H) k l w ρ r R U b Z v →
      repeated H κ Z v)
    (h : expansion X c β φ ψ S o T σ D i k l w ρ r R U b) :
    placed X c β φ ψ S o T σ D i κ := by
  obtain ⟨H,hH,A,hA,tag,turn,x,y,P,j,u,s,a,e,t,g⟩ := h
  exact ⟨H,hH,A,hA,tag,turn,x,y,P,j,u,s,a,e,
    fun a y z => (t a y z).mono fun _ h => f H _ _ h,g⟩

end
end TargetThinVolume

#print axioms TargetThinVolume.expansion
#print axioms TargetThinVolume.place
