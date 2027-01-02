import TargetThinNull.FrontRow
import TargetThinNull.Replace

/-! A projected first-position error may leave a lower polynomial and a scalar. -/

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

def corrected (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (π : X.R →ₗ[ℂ] V) (σ : V → X.R) (o : Ops V)
    (W' : Word V → ℂ) (L : List (Word V)) (P : Word V → Prop) (E : SumOf V) : Prop :=
  ∃ (Y : SumOf V) (l : ℕ) (D : Fin l → SumOf X.R) (b : Fin l → ℂ),
    uses P Y ∧ equal W' (thetaPlus o) L E (Y ++ imageRow π (combination b D)) ∧
      frontTest X c β φ ψ π σ D b

theorem polynomial (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (r : ∀ v, π (σ v) = v)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W₀ w)
    (a : ∀ w ∈ L, future w) (u : P []) {E : SumOf V}
    (h : corrected X c β φ ψ π σ o W' L P E) :
    discarded W' (thetaPlus o) L P E := by
  obtain ⟨Y,l,D,b,y,t,f⟩ := h
  exact replace t y (discard per lim (project_front hc hS hW grow r hl f)
    (legal_join.mp t.2.1).2 a u)

end
end TargetThinNull

#print axioms TargetThinNull.corrected
#print axioms TargetThinNull.polynomial
