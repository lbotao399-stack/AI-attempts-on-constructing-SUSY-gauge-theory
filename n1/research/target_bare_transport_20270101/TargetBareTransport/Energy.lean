import TargetBareTransport.LimitData

/-! The same further sequence, real limit and continuum Hilbert data are retained in the energy clause. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
variable {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ} {W : Word Y.R → ℂ}

def energy (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ) : Prop :=
  ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W →
    ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧
      (ℓ ≤ 0 → Nonempty (LimitData X W))

theorem move_energy (h : IsBare X mix ι) (k : IsBare Y mix κ) {e : ℕ → ℝ}
    (E : energy X c β e) : energy Y c β e := by
  intro φ ψ T V a b l r
  obtain ⟨q,t,f,s,w⟩ := E φ ψ _ _ a b (cutoff h k l) (period h k r)
  exact ⟨q,t,f,s,fun le => (w le).map (limitData h k)⟩

end
end TargetBareTransport

#print axioms TargetBareTransport.energy
#print axioms TargetBareTransport.move_energy
