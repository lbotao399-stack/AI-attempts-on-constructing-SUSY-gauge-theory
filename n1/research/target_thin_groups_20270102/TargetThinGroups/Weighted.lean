import TargetThinGroups.Price

/-! The original expansion on a board. A convergent partial sum must have an account at every spatial root, at the very same cutoff and with the original vacuum. -/

namespace TargetThinGroups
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
open TargetThinQuotient TargetThinVolume
variable {k l : ℕ} {w F B r U b : ℝ} {x₀ M : ℕ → ℝ}
variable {L D₀ c₀ J C P₀ b₀ b₁ b₂ : ℝ} {j q : ℕ}
def weighted (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ) (o : Ops V) (T : ℕ → Word V → ℂ)
    (σ : V → X.R) (D : SumOf V) (i k l : ℕ)
    (D₀ c₀ K B C P₀ b₀ b₁ b₂ : ℝ) (M : ℕ → ℝ) (j q : ℕ) (w R U : ℝ) : Prop :=
  ∃ (H : ℕ) (_ : NeZero H) (A : Type) (_ : Finite A)
      (tag : A → Bool) (turn : Fin 4 → A → A) (x y : A)
      (P : (Index → A) → SumOf X.R),
    tag x = true ∧ tag y = false ∧
    (∀ a, Tiling H (kind tag) a → ∀ t ∈ P a, Separate (p (ψ i)) t.2) ∧
    positions o (p (ψ i)) (T i) H tag turn (fun a => ‖applySum (S (ψ i)) (P a)‖) ∧
    (∀ a, Tiling H (kind tag) a → (∀ j, tag (a j) = false) → P a = [(1,[])]) ∧
    (∀ a, Tiling H (kind tag) a → (∀ j, tag (a j) = true) →
      ∃ᶠ n in atTop, charged (Cell H) k l D₀ c₀ K B C P₀ b₀ b₁ b₂ M j q w R U (vacuum (N (ψ i) (φ n)) (β (ψ i) (φ n)) c)
        (integral X c β (ψ i) (φ n) (P a))) ∧
    ‖applySum (S (ψ i)) (P (pair H turn x y))‖ =
      ‖applySum (S (ψ i)) (gram X σ D)‖


theorem to_expansion {R : ℝ} (a : ∀ i ≥ j, prepared 1 D₀ (c₀/2) 1 B (M i))
    (elig : ∀ i ≥ j, eligible D₀ c₀ K (M i))
    (hd : 0 ≤ D₀) (hc : 0 < c₀) (hb : 0 ≤ B) (hC : 1 ≤ C)
    (t : ∀ i ≥ j, 3 * M i ≤ M (i+1)) (hq : j ≤ q) (p8 : 8 ≤ P₀)
    (f : 0 ≤ b₁) (z : 0 ≤ b₂)
    (h : weighted X c β φ ψ S o T σ D i k l D₀ c₀ K B C P₀ b₀ b₁ b₂ M j q w R U) :
    TargetThinVolume.expansion X c β φ ψ S o T σ D i k l w
      (radius C P₀) (spectator B C) R U (cap b₀ b₁ b₂) := by
  obtain ⟨H,hH,A,hA,tag,turn,x,y,P,v,u,s,g,e,m,b⟩ := h
  exact ⟨H,hH,A,hA,tag,turn,x,y,P,v,u,s,g,e,
    fun a' y' z' => (m a' y' z').mono fun _ h' =>
      discharge a elig hd hc hb hC t hq p8 f z h',b⟩

end
end TargetThinGroups

#print axioms TargetThinGroups.weighted
#print axioms TargetThinGroups.to_expansion
