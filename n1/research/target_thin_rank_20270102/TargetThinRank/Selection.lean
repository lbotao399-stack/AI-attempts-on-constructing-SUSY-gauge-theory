import TargetThinRank.Control
import TargetThinRank.Nearby

/-! Realize each target coefficient list by a vector of the same actual plane at each sufficiently fine grid. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : I → Experiment X.R E}
variable {ν : ℕ} {U C : ℕ × ℕ → Fin ν → E} {P : ℕ × ℕ → Fin ν → E →L[ℂ] ℂ}
    {L : ℕ × ℕ → E ≃L[ℂ] E} {B : ℝ}
variable {J J₀ : Type} [Fintype J₀] {b : Module.Basis J₀ ℂ E}
    {ρ : ℕ → E ≃ₗ[ℂ] E} {D : ℕ → J → Block I} {F₀ : J → E →L[ℂ] ℂ}


theorem cluster_from_row (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (pos : 0 ≤ B) (tri : ∀ᶠ k in stages, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) stages (𝓝 0))
    (src : onRows X c β φ ψ T L U B)
    (sh : short W₀ T ρ D b F₀) (free : Module.finrank ℂ (common F₀) = ν)
    (i : I) {l : ℕ} {D' : Fin l → SumOf X.R} {F : E →ₗ[ℂ] (Fin l → ℂ)}
    (same : ∀ y, row (T i) y = combination (F y) D')
    {x : E} (hx : x ∈ nullSpace W₀ T) :
    cluster X c β φ ψ D' (F x) (T i).spectator := by
  intro δ hδ
  have n' := nearby hc hp hN a hS hW grow pos tri err src sh free hx F hδ
  rw [stages, eventually_curry_iff] at n'
  have r := plane_control hp pos tri err src i (M := 2 * ‖x‖) (by positivity)
  apply (r.and n').frequently.mono
  rintro u ⟨⟨A,K,d,ha,hd,g⟩,w⟩
  refine ⟨A,K,d,ha,hd,?_⟩
  apply (g.and w).frequently.mono
  rintro v ⟨h, y, hy, b', c'⟩
  refine ⟨F y,c',on_lattice hc ?_⟩
  rw [← same]
  exact h y hy b'

end
end TargetThinRank

#print axioms TargetThinRank.cluster_from_row
