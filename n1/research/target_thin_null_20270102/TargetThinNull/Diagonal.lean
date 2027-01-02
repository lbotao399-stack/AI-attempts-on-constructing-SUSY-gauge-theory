import TargetThinNull.Levels

/-! The same schedule need not work for other words. At a given accuracy it suffices to find cofinally many good interior levels for this list. -/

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

theorem diagonal [FiniteDimensional ℂ E] [Fintype J]
    (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (r : ∀ v, π (σ v) = v)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W₀ w)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (cp : IsCompact (closure U)) (ab : above U) (s : ∀ w ∈ L, usable G U w)
    (b : tsupport f ⊆ U) (test : directions H Y)
    (dim : ∀ᶠ q in atTop, Module.finrank ℂ H ≤ Module.finrank ℂ (Y q))
    (t : J → H) (pass : ∀ δ : ℝ, 0 < δ → ∃ᶠ q in atTop,
      columns X c β φ ψ π σ S o T W' L (lower G k U) v f u P₀ (Y q)
        ((k : ℝ)/2) A (R q) (slow C (x q)) δ) :
    ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧ ∀ i : ℕ,
      measuredLevel W' (thetaPlus o) L (lower G k U) [(v,f)] u (fun j => P₀ (t j))
        ((k : ℝ)/2) A (R (τ i)) (slow C (x (τ i))) (1 / ((i : ℝ) + 1)) := by
  obtain ⟨d,y,_,cd,hy⟩ := top_error test dim P₀ t
  have gr : ∀ i : ℕ, ∃ q ≥ i, measuredLevel W' (thetaPlus o) L (lower G k U)
      [(v,f)] u (fun j => P₀ (t j)) ((k : ℝ)/2) A (R q)
      (slow C (x q)) (1 / ((i : ℝ) + 1)) := by
    intro i
    have ep : 0 < 1 / ((i : ℝ) + 1) := by positivity
    obtain ⟨q,cq,ge,ne⟩ := ((pass _ ep).and_eventually
      ((eventually_ge_atTop i).and (cd.eventually (gt_mem_nhds ep)))).exists
    have h := use_columns cq (hy q)
    rw [max_eq_left (le_of_lt ne)] at h
    exact ⟨q,ge,board_level hc hS hW grow hp hN a per lim r hl st
      cp ab (fun w hh => (s w hh).1) b (unit_lower ..) h⟩
  choose τ gt hτ using gr
  exact ⟨τ,tendsto_atTop_mono gt tendsto_id,hτ⟩

end
end TargetThinNull

#print axioms TargetThinNull.diagonal
