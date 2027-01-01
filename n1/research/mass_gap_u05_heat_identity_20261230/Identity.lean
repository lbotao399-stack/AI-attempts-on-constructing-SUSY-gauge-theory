import ThermalWords.NormalizedLimit
import ThermalWords.LocalTolerance

/-! A finite all-source identity with a positive scalar, a coefficient-level error, and fixed-lattice convergence after division inside the integral. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open XuGap.ActualU1AdmittedPolarityU01
open scoped ComplexOrder

def HeatIdentity : Prop :=
  ∀ (n : ℕ) [NeZero n], Even n →
    (∀ (U : Config n) (u : ℝ),
      0 < scalar U u ∧ (transfer (wilsonH U) u + 1).det = ((scalar U u ^ 2 : ℝ):ℂ) ∧
      (∀ m : ℝ, m < 1 → ∀ P : Obs n, prepared (adjusted m P) (wilsonH U) u m =
        berezinOf (charge * withMass (smooth U u) m) P * (scalar U u:ℂ)) ∧
      (∀ m : ℝ, 0 ≤ m → m ≤ 1 → 0 < (softValue 1 u m U).re ∧ (softValue 1 u m U).im = 0)) ∧
    (∀ (P : Config n → Obs n) (β u : ℝ), heatRead β u 0 P = tilted β u 0 P) ∧
    (∀ (P : Config n → Obs n), P ∈ Good n → ∀ β m : ℝ, |m| ≤ 1 → m < 1 →
      (∀ u : ℝ, 0 ≤ u →
        ‖linkRead β (corrected P u m) - linkRead β (sharpValue P m)‖ ≤
          cost β P * (|1-m| * Real.exp (-u))) ∧
      Tendsto (fun u => linkRead β (corrected P u m)) atTop (𝓝 (linkRead β (sharpValue P m))) ∧
      (denominator (n:=n) β m ≠ 0 →
        Tendsto (fun u => compensated β u m P) atTop (𝓝 (expect β m P))))

theorem heat_identity : HeatIdentity := by
  intro n _ he
  refine ⟨fun U u => ⟨scalar_pos U u,partition_det (actual_wilson_hermitian U) u,
    fun m hm P => measured_exact he hm P U u,fun m => local_pos' he U u⟩,
    fun P β u => heat_eq he P β u,?_⟩
  intro P g β m hm h
  refine ⟨?_,heat_limit he g β hm h,normalized_limit he g hm h⟩
  intro u hu
  rw [corrected_eq he h]
  exact cost_error g β hu hm

#print axioms ThermalWords.HeatIdentity
#print axioms ThermalWords.heat_identity

end ThermalWords
end
