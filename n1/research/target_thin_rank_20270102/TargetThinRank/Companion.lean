import TargetThinRank.Attached
import TargetThinRank.Equality

/-! A companion observation on the identical physical array can carry internal coincidences. -/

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

theorem companion (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (pos : 0 ≤ B) (tri : ∀ᶠ k in stages, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) stages (𝓝 0))
    (src : onRows X c β φ ψ T L U B)
    (sh : short W₀ T ρ D b F₀) (free : Module.finrank ℂ (common F₀) = ν)
    {M : ∀ k : ℕ × ℕ, E →ₗ[ℂ] Observable (N (ψ k.1) (φ k.2))}
    {O : ∀ k : ℕ × ℕ, Observable (N (ψ k.1) (φ k.2))}
    (m : ∀ k x, Tame (M k x)) (o : ∀ k, Tame (O k))
    {z : ℂ} {g : E →L[ℂ] ℂ}
    (s : Tendsto (fun k => datum (β (ψ k.1) (φ k.2)) c (O k)) stages (𝓝 z))
    (t : ∀ j, Tendsto (fun k => pair (β (ψ k.1) (φ k.2)) c (M k (b j)) (O k))
      stages (𝓝 (g (b j))))
    (cost : priced stages c (fun k => β (ψ k.1) (φ k.2))
      (fun k => plane (L k) (U k)) M O) :
    ∀ x ∈ nullSpace W₀ T, g x = 0 := by
  haveI : stages.NeBot := by
    constructor
    intro h
    have k : ∀ᶠ _ in stages, False := by rw [h]; simp
    rw [stages,eventually_curry_iff] at k
    obtain ⟨_,u⟩ := k.exists
    exact u.exists.choose_spec
  have d := dimension hc hp hN a hS hW grow pos tri err src sh free
  exact attach (F := fun i => scaled W₀ (T i)) (fun i => limit_scaled hS hW grow (T i))
    (finite_planes hc hp hN a pos tri err src) ((effective L pos tri err).mono fun _ e =>
      d.le.trans e.1.ge) hc m o s t cost

end
end TargetThinRank

#print axioms TargetThinRank.companion
