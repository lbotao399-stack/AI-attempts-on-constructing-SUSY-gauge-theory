import VisibleModes.VisiblePanel

/-! A pointwise certificate for a nonzero signal at one regulator.
All placements and both deterministic singleton maps can change
at the next regulator. The full roster and the powers of its
positive mass are unchanged by taking the linear combination. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {s : ActualU1ResidualStage}
    {ι : Type} [Fintype ι] (Y : VisibleFamily s n Ω ι)
variable {d : ℕ}
local notation "Panel" => Matrix (Fin d → Fin 3) (Fin d → Fin 3) ℂ

def VisibleFamily.signal (g : ℝ) : Prop :=
  ∃ (k : ℕ) (l r : ι → (Fin k → Fin 3)) (p q : Fin k → Fin 3 → ℂ)
    (G : Matrix (Fin k → Fin 3) (Fin k → Fin 3) ℂ) (z : ℂ) (E : ℝ),
    visible_subtractions p q G (Y.panel l r) ∧
    (∀ i j, ‖G i j - (z • (1 : Matrix (Fin k → Fin 3) (Fin k → Fin 3) ℂ)) i j‖ ≤ E) ∧
    (3:ℝ)^k * ((3:ℝ)^k * E) ≤ ‖z‖/2 ∧ g ≤ ‖z‖/2

theorem VisibleFamily.extract (hr : 0 < s.rho) {P : ℝ} (hp : Y.budget P)
    {g : ℝ} (h : Y.signal g) :
    ∃ v : ι → ℂ, (∀ i, ‖v i‖ ≤ 1) ∧ g ≤ ‖∫ ω, (Y.reweight v).source ω ∂Y.seaLaw‖ := by
  obtain ⟨k,l,r,p,q,G,z,E,hc,he,hz,hg⟩ := h
  obtain ⟨v,hv,_,hw,hm⟩ := visible_cancel p q G z E he hz
  refine ⟨fun i => visible_choice v (l i) * conj (visible_choice v (r i)),?_,?_⟩
  · intro i
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hw _) (norm_nonneg _) (hw _)
  · rw [Y.panel_sum l r hr hp,← visible_subtract v p q hv G _ hc]
    exact hg.trans hm

theorem VisibleFamily.reweight_integral (hr : 0 < s.rho) {P : ℝ} (hp : Y.budget P)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (b : ℝ) :
    (∫ ω, ‖(Y.reweight z).source ω - (Y.reweight z).low b ω‖ ∂Y.seaLaw) ≤
      ∫ ω, Y.error b ω ∂Y.seaLaw := by
  have a := Y.reweight_budget z hz hp
  exact integral_mono (((Y.reweight z).finite_source hr a).sub
    ((Y.reweight z).finite_low hr a b)).norm (Y.finite_error hr hp b)
      (Y.reweight_error z hz b)

theorem VisibleFamily.support (hr : 0 < s.rho) {P : ℝ} (hp : Y.budget P)
    {g : ℝ} (h : Y.signal g) (b : ℝ) :
    ∃ v : ι → ℂ, (∀ i, ‖v i‖ ≤ 1) ∧
      g - (∫ ω, Y.error b ω ∂Y.seaLaw) ≤
        ∫ ω in (Y.reweight v).hit b, Y.weight ω ∂Y.seaLaw ∧
      g - (∫ ω, Y.error b ω ∂Y.seaLaw) ≤
        Y.seaLaw.real ((Y.reweight v).hit b) * visible_price n P s.rho := by
  obtain ⟨v,hv,hg⟩ := Y.extract hr hp h
  have a := Y.reweight_budget v hv hp
  have e := Y.reweight_integral hr hp v hv b
  refine ⟨v,hv,?_,?_⟩
  · refine (sub_le_sub hg e).trans (((Y.reweight v).hit_mass hr a b).trans ?_)
    exact integral_mono ((Y.reweight v).finite_weight hr a).integrableOn
      (Y.finite_weight hr hp).integrableOn (Y.reweight_cap v hv)
  · exact (sub_le_sub hg ((norm_integral_le_integral_norm _).trans e)).trans
      ((Y.reweight v).hit_signed hr a b)

#print axioms XuGap.VisibleFamily.signal
#print axioms XuGap.VisibleFamily.extract
#print axioms XuGap.VisibleFamily.reweight_integral
#print axioms XuGap.VisibleFamily.support
end XuGap
