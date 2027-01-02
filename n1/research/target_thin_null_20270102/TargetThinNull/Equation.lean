import TargetThinNull.Selection
import TargetThinNull.Polynomial

/-! Insert a family of corrected lattice equations. The same lower polynomial works for all words on the list. -/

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

def equation (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (π : X.R →ₗ[ℂ] V) (σ : V → X.R) (o : Ops V)
    (W' : Word V → ℂ) (L : List (Word V)) (P : Word V → Prop) (E : SumOf V) : Prop :=
  ∃ (Y : SumOf V) (l : ℕ) (D : Fin l → SumOf X.R) (b : Fin l → ℂ),
    uses P Y ∧ equal W' (thetaPlus o) L E (Y ++ imageRow π (combination b D)) ∧
    ∀ q : Word V, Disjoined q →
      (∀ t ∈ imageRow π (combination b D), Disjoined (t.2 ++ q)) →
        cluster X c β φ ψ D b (q.map fun e => (σ e.1,e.2))

theorem cancel (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (r : ∀ v, π (σ v) = v)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W₀ w)
    (f : ∀ w ∈ L, future w) (u : P []) {E : SumOf V}
    (h : equation X c β φ ψ π σ o W' L P E) :
    discarded W' (thetaPlus o) L P E := by
  obtain ⟨Y,l,D,b,y,t,v⟩ := h
  exact polynomial hc hS hW grow per lim r hl f u
    ⟨Y,l,D,b,y,t,fun q d e => select hp hN a (v q d e)⟩

end
end TargetThinNull

#print axioms TargetThinNull.equation
#print axioms TargetThinNull.cancel
