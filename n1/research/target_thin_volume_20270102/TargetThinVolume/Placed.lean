import TargetThinVolume.Native

/-! One selected period. The scalar identification of the two occupied cells allows a unit phase. The homogeneous test uses the same raw word polynomials on that period. -/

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
def placed (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ) (o : Ops V) (T : ℕ → Word V → ℂ)
    (σ : V → X.R) (D : SumOf V) (i : ℕ) (κ : ℝ) : Prop :=
  ∃ (H : ℕ) (_ : NeZero H) (A : Type) (_ : Finite A)
      (tag : A → Bool) (turn : Fin 4 → A → A) (x y : A)
      (P : (Index → A) → SumOf X.R),
    tag x = true ∧ tag y = false ∧
    (∀ a, Tiling H (kind tag) a → ∀ t ∈ P a, Separate (p (ψ i)) t.2) ∧
    positions o (p (ψ i)) (T i) H tag turn (fun a => ‖applySum (S (ψ i)) (P a)‖) ∧
    (∀ a, Tiling H (kind tag) a → (∀ j, tag (a j) = false) → P a = [(1,[])]) ∧
    (∀ a, Tiling H (kind tag) a → (∀ j, tag (a j) = true) →
      ∃ᶠ n in atTop, repeated H κ (vacuum (N (ψ i) (φ n)) (β (ψ i) (φ n)) c)
        (integral X c β (ψ i) (φ n) (P a))) ∧
    ‖applySum (S (ψ i)) (P (pair H turn x y))‖ =
      ‖applySum (S (ψ i)) (gram X σ D)‖

theorem on_period (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (per : PeriodicLaws o (fun m => p (ψ m)) T)
    (g : placed X c β φ ψ S o T σ D i κ) (a : 0 ≤ κ) :
    ‖applySum (S (ψ i)) (gram X σ D)‖ ≤ κ ^ 2 := by
  obtain ⟨H,hH,A,hA,tag,turn,x,y,P,l,u,s,h,e,z,r⟩ := g
  rw [← r]
  exact extract_torus (fixed_period hc hS per l u s h e z) a

end
end TargetThinVolume

#print axioms TargetThinVolume.placed
#print axioms TargetThinVolume.on_period
