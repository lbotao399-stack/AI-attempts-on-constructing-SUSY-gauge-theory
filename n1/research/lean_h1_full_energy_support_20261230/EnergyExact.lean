import EnergyClaim

/-!
# Smooth orthonormal approximate eigenvectors at a real energy
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Energy

def AtEnergy (T : Theory) (u : ℝ) : Prop :=
  ∃ v : ℕ → T.U.smooth, Orthonormal ℂ (fun n => (v n : T.H)) ∧
    (∀ n, ⟪(T.Ω : T.H), (v n : T.H)⟫_ℂ = 0) ∧
    Tendsto (fun n => ‖(T.U.P 0 (v n) : T.H) - (u : ℂ) • (v n : T.H)‖) atTop (𝓝 0)

def Exact : Prop := EnergySupport ∧ ∀ T : Theory, SYM T →
  ∀ e : ℝ, 0 < e → (∀ d : ℝ, 0 < d → (T.U.SpectrumIn (gapped d) ↔ d ≤ e)) →
  ∀ u : ℝ, AtEnergy T u ↔ e ≤ u

#print axioms GoT.Energy.AtEnergy
#print axioms GoT.Energy.Exact
end GoT.Energy
