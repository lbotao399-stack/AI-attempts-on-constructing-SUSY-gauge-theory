import TargetThinNull.Columns
import TargetThinNull.Basis

/-! There is no need for a rate of convergence of the fitted equations. The perturbation of every top component is taken before the seminorm estimate. -/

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
variable {B I J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {u : I → B} {z : J → B} {δ A Q M w : ℝ} {v : V} {f : Test} {U : Set Space}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Submodule ℂ E} {Y : ℕ → Submodule ℂ E} {P₀ : E →ₗ[ℂ] B}
variable {k : ℕ} {G : ℕ → Set V} {x R γ : ℕ → ℝ} {C : ℝ}

theorem measured_levels [FiniteDimensional ℂ E] [Fintype J]
    (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (r : ∀ v, π (σ v) = v)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W₀ w) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (cp : IsCompact (closure U)) (ab : above U) (s : ∀ w ∈ L, usable G U w)
    (b : tsupport f ⊆ U) (test : directions H Y)
    (dim : ∀ᶠ q in atTop, Module.finrank ℂ H ≤ Module.finrank ℂ (Y q))
    (t : J → H) (conv : Tendsto γ atTop (𝓝 0))
    (ch : ∀ᶠ q in atTop, columns X c β φ ψ π σ S o T W' L (lower G k U)
      v f u P₀ (Y q) ((k : ℝ)/2) A (R q) (slow C (x q)) (γ q)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ q in atTop, 0 ≤ e q ∧ measuredLevel W' (thetaPlus o) L (lower G k U)
        [(v,f)] u (fun j => P₀ (t j)) ((k : ℝ)/2) A (R q) (slow C (x q)) (e q) := by
  obtain ⟨d,y,pd,cd,hy⟩ := top_error test dim P₀ t
  refine ⟨fun q => max (γ q) (d q),?_,?_⟩
  · simpa using conv.max cd
  filter_upwards [ch] with q cs
  exact ⟨(pd q).trans (le_max_right ..),board_level hc hS hW grow hp hN a per lim
    r hl st cp ab (fun w hh => (s w hh).1) b (unit_lower ..) (use_columns cs (hy q))⟩

end
end TargetThinNull

#print axioms TargetThinNull.measured_levels
