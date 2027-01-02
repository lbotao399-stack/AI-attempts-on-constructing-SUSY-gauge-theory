import TargetThinRank.Equality

/-! Simultaneous approximation of a null vector and its prescribed coefficient readout. -/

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


theorem nearby (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (pos : 0 ≤ B) (tri : ∀ᶠ k in stages, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) stages (𝓝 0))
    (src : onRows X c β φ ψ T L U B)
    (sh : short W₀ T ρ D b F₀) (free : Module.finrank ℂ (common F₀) = ν)
    {x : E} (hx : x ∈ nullSpace W₀ T) {l : ℕ} (F : E →ₗ[ℂ] (Fin l → ℂ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in stages, ∃ y ∈ plane (L k) (U k), ‖y‖ ≤ 2 * ‖x‖ ∧ ‖F y - F x‖ ≤ δ := by
  obtain ⟨K,h⟩ := Submodule.exists_isCompl (nullSpace W₀ T)
  let G := F.toContinuousLinearMap
  let ε := min 1 (δ / (1 + ‖G‖ * ‖x‖))
  have e : 0 < ε := by unfold ε; positivity
  filter_upwards [recovery hc hp hN a hS hW grow pos tri err src sh free h e] with k r
  obtain ⟨m',w⟩ := r
  let y := m' ⟨x,hx⟩
  have n : ‖(y : E) - x‖ ≤ ε * ‖x‖ := (w ⟨x,hx⟩).2
  refine ⟨y,y.property,?_,?_⟩
  · have q := mul_le_mul_of_nonneg_right (show ε ≤ 1 from min_le_left _ _) (norm_nonneg x)
    linarith [norm_le_norm_sub_add (y : E) x]
  rw [← map_sub]
  refine (G.le_opNorm _).trans ((mul_le_mul_of_nonneg_left n (norm_nonneg G)).trans ?_)
  have t : ε * (1 + ‖G‖ * ‖x‖) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith

end
end TargetThinRank

#print axioms TargetThinRank.nearby
