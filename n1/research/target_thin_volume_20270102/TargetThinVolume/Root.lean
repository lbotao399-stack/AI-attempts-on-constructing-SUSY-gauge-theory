import TargetThinVolume.Expanded

/-! The cutoff-first estimate (25) with a unit prefactor at sufficiently late scales. The rates are uniform in the tested polynomial. The board, the representatives at each period and the converging subnet of coefficients may depend on the test. -/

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
theorem estimate (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (right : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (g : growth x₀ M) (h : k ≤ 4) (a : 0 ≤ F) (d : 0 < B) (s : 0 < r) (u : 0 ≤ U) :
    ∀ᶠ q in atTop, ∀ D : SumOf V, (∀ t ∈ D, future t.2) →
      (∃ᶠ i in atTop, expansion X c β φ ψ S o T σ D i k l w
        (slow F (x₀ q))⁻¹ r (M q / B) U b) →
      osNorm W' (thetaPlus o) D ≤ M q ^ (-(w+1) + 8/100) := by
  filter_upwards [uniform (m := l) (w := w) (b := b) g h a d s u,
    (growth_large g).eventually (eventually_ge_atTop B)] with q priceq mq
  intro D hf hy
  apply reading hc hS hW per lim right st hl hf (Real.rpow_pos_of_pos (d.trans_le mq) _).le
  refine hy.mono fun i e => place ?_ e
  intro H inst Z v seq
  have j := priceq H Z v 1 le_rfl seq
  rwa [TargetThinQuotient.price,one_mul] at j

end
end TargetThinVolume

#print axioms TargetThinVolume.estimate
