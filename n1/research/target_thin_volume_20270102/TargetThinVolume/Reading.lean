import TargetThinVolume.Placed

/-! The period limit is taken after the cutoff limit. Use the actual projected reflection order to compare a possibly complex finite-period value to the forward norm. -/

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
open TargetThinQuotient
variable {κ : ℝ} {P : Word V → Prop} {L : List (Word V)}
theorem reading (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (r : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (a : ∀ t ∈ D, future t.2)
    (p : 0 ≤ κ) (z : ∃ᶠ i in atTop, placed X c β φ ψ S o T σ D i κ) :
    osNorm W' (thetaPlus o) D ≤ κ := by
  have t := sum_limit (F := fun i => S (ψ i)) (W := W) (gram X σ D)
    (fun t ht => hW _ (gram_disjoined r st a t ht))
  have h : ‖applySum W (gram X σ D)‖ ≤ κ ^ 2 :=
    le_of_tendsto_of_tendsto_of_frequently t.norm tendsto_const_nhds
      (z.mono fun _ ht => on_period hc hS per ht p)
  rw [value_gram,rawForm_os per lim r st hl a] at h
  exact Real.sqrt_le_iff.mpr ⟨p, (Complex.re_le_norm _).trans h⟩

end
end TargetThinVolume

#print axioms TargetThinVolume.reading
