import TargetThinRank.Lattice
import TargetThinRank.Upper

/-! The inequalities meet at the classical dimension. No limit extraction of the plane is necessary. -/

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

theorem dimension (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (pos : 0 ≤ B) (tri : ∀ᶠ k in stages, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) stages (𝓝 0))
    (src : onRows X c β φ ψ T L U B)
    (sh : short W₀ T ρ D b F₀) (free : Module.finrank ℂ (common F₀) = ν) :
    Module.finrank ℂ (nullSpace W₀ T) = ν :=
  le_antisymm ((field_upper sh).trans_eq free)
    (field_lower hc hp hN a hS hW grow pos tri err src)

theorem recovery (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (pos : 0 ≤ B) (tri : ∀ᶠ k in stages, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) stages (𝓝 0))
    (src : onRows X c β φ ψ T L U B)
    (sh : short W₀ T ρ D b F₀) (free : Module.finrank ℂ (common F₀) = ν)
    {K : Submodule ℂ E} (h : IsCompl (nullSpace W₀ T) K) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ k in stages, ∃ J : nullSpace W₀ T ≃ₗ[ℂ] plane (L k) (U k), ∀ x : nullSpace W₀ T,
      (nullSpace W₀ T).projectionOnto K h (J x) = x ∧ ‖(J x : E) - x‖ ≤ ε * ‖x‖ := by
  have r := dimension hc hp hN a hS hW grow pos tri err src sh free
  exact linear_lift (F := fun i => scaled W₀ (T i)) h
    (fun i => limit_scaled hS hW grow (T i)) (finite_planes hc hp hN a pos tri err src)
    ((effective L pos tri err).mono fun _ u => le_trans r.le u.1.ge) e

end
end TargetThinRank

#print axioms TargetThinRank.dimension
#print axioms TargetThinRank.recovery
