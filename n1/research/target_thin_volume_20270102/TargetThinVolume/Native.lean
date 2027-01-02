import TargetThinVolume.Form

/-! Every placement is read on one raw array with the same fitted couplings and fixed period and cutoff subsequences. Empty places have the actual lattice vacuum. -/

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
theorem fixed_period (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (per : PeriodicLaws o (fun m => p (ψ m)) T)
    (live : tag x = true) (idle : tag y = false)
    (sep : ∀ a, Tiling H (kind tag) a → ∀ t ∈ P a, Separate (p (ψ i)) t.2)
    (h : positions o (p (ψ i)) (T i) H tag turn
      (fun a => ‖applySum (S (ψ i)) (P a)‖))
    (empty : ∀ a, Tiling H (kind tag) a → (∀ j, tag (a j) = false) → P a = [(1,[])])
    (occupied : ∀ a, Tiling H (kind tag) a → (∀ j, tag (a j) = true) →
      ∃ᶠ n in atTop, repeated H κ (vacuum (N (ψ i) (φ n)) (β (ψ i) (φ n)) c)
        (integral X c β (ψ i) (φ n) (P a))) :
    torus κ (applySum (S (ψ i)) (P (pair H turn x y))) := by
  let R := fun n a => integral X c β (ψ i) (φ n) (P a)
  let B := fun n => vacuum (N (ψ i) (φ n)) (β (ψ i) (φ n)) c
  have g : ∀ a, Tiling H (kind tag) a →
      Tendsto (fun n => ratio R B n a) atTop (𝓝 ‖applySum (S (ψ i)) (P a)‖) :=
    fun a z => (cutoff hS _ _ (sep _ z)).norm
  refine ⟨H,‹NeZero H›,A,‹Finite A›,tag,turn,x,y,B,R,_,live,idle,
    Eventually.of_forall fun _ => vacuum_ne _ _ hc,compatible_of_positions per h g,
    g,?_,occupied,cutoff hS _ _ (sep _ (tiled ..))⟩
  intro a z t
  exact Eventually.of_forall fun n => by
    unfold R B
    rw [empty a z t,empty_integral]

end
end TargetThinVolume

#print axioms TargetThinVolume.fixed_period
