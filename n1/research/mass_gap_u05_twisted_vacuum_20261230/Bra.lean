import TwistedVacuum.Line
import TwistedVacuum.Terminal

/-! A uniform integrable majorant for the terminal densities after pairing with the bra. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators
variable {X : ℕ → ℕ → Type} [∀ s N, PseudoMetricSpace (X s N)]
variable {q : Scale}
open MeasureTheory

def Densities (C t d e : ℝ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (f g : Y → ℂ) (M : Y → ℝ),
    Integrable f μ ∧ Integrable g μ ∧ Integrable M μ ∧
    d = (∫ z, f z ∂μ).re ∧ e = (∫ z, g z ∂μ).re ∧ (∫ z, M z ∂μ) ≤ C ∧
    ∀ᵐ z ∂μ, ‖g z‖ ≤ M z ∧ Line (M z) t (f z) (g z)

theorem Densities.integrate {C t d e : ℝ} (h : Densities C t d e) (ht : 0 ≤ t) :
    |d - e| ≤ C * t ∧ |e| ≤ C := by
  obtain ⟨Y,m,μ,f,g,M,hf,hg,hm,rfl,rfl,hb,hz⟩ := h
  constructor
  · rw [← Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans
    rw [← integral_sub hf hg]
    have hl : ∀ᵐ z ∂μ, ‖f z - g z‖ ≤ M z * t := by
      filter_upwards [hz] with z h'
      rw [← dist_eq_norm]
      exact h'.2.estimate ((norm_nonneg _).trans h'.1) ht
    have hp := norm_integral_le_of_norm_le (f := fun z => f z - g z) (hm.mul_const t) hl
    rw [integral_mul_const] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right hb ht)
  · apply (Complex.abs_re_le_norm _).trans
    exact (norm_integral_le_of_norm_le hm (hz.mono fun _ h' => h'.1)).trans hb

def PairingBounds (p r : Arrays X) (d e : ℕ → ℝ) : Prop :=
  ∃ C, ∀ᶠ N in atTop, Densities C (dist (p 0 N) (r 0 N)) (d N) (e N)

theorem PairingBounds.stable {p r : Arrays X} {d e : ℕ → ℝ} (h : PairingBounds p r d e) :
    Stable p r d e ∧ ∃ T, ∀ᶠ N in atTop, |e N| ≤ T := by
  obtain ⟨C,hC⟩ := h
  exact ⟨⟨C,hC.mono fun _ h' => (h'.integrate dist_nonneg).1⟩,
    ⟨C,hC.mono fun _ h' => (h'.integrate dist_nonneg).2⟩⟩

#print axioms TwistedVacuum.Densities
#print axioms TwistedVacuum.Densities.integrate
#print axioms TwistedVacuum.PairingBounds
#print axioms TwistedVacuum.PairingBounds.stable

end TwistedVacuum
end
