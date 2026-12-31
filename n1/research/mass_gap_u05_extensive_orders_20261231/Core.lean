import LinkVolume.Integration
import LinkVolume.SeaEigen

/-! A fixed radial parameter works for every even geometry. Only the inverse side length is scaled in the link neighborhood. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}
open BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeGap XuGap.ActualU1SourceWellDefinedU01
variable {ρ : ℝ} {g : Geometry}

def Core (c ρ : ℝ) : Prop :=
  0 < c ∧ 0 < ρ ∧ 25214976*ρ ≤ 1 ∧ ∀ P : Mat2, ‖1-P‖ ≤ 4*ρ → c ≤ collar P

theorem some_core : ∃ c ρ, Core c ρ := by
  obtain ⟨c,ε,p,q,t⟩ := collar_core
  refine ⟨c,min (ε/4) (1/25214976),p,lt_min (by positivity) (by norm_num),?_,?_⟩
  · linarith [min_le_right (ε/4) (1/25214976)]
  exact fun P h => t P (h.trans (by linarith [min_le_left (ε/4) (1/25214976)]))

theorem side_one (g : Geometry) : 1 ≤ (g.n:ℝ) := by
  exact_mod_cast (le_trans (by decide : 1 ≤ 2) g.lower)

theorem side_pos (g : Geometry) : 0 < (g.n:ℝ) := zero_lt_one.trans_le (side_one g)

theorem Core.radius (a : Core c ρ) (g : Geometry) :
    0 < ρ/(g.n:ℝ) ∧ ρ/(g.n:ℝ) ≤ ρ ∧ ρ ≤ 1 ∧ 25214976*(g.n:ℝ)*(ρ/g.n) ≤ 1 := by
  have h := side_pos g
  refine ⟨div_pos a.2.1 h,div_le_self a.2.1.le (side_one g),by linarith [a.2.2.1],?_⟩
  rw [mul_assoc, mul_div_cancel₀ _ h.ne']
  exact a.2.2.1

theorem Core.gauge_cost (a : Core c ρ) (g : Geometry) (b : β ≤ (g.n:ℝ)^2) :
    8*β*(ρ/(g.n:ℝ))^2 ≤ 1 := by
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b
    (show (0:ℝ) ≤ 8 by norm_num)) (sq_nonneg _))
  have u : 8*ρ ≤ 1 := by linarith [a.2.1,a.2.2.1]
  have t := mul_le_one₀ u a.2.1.le (a.radius g).2.2.1
  rw [div_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 2 (side_pos g).ne')]
  linarith

#print axioms LinkVolume.Core
#print axioms LinkVolume.some_core
#print axioms LinkVolume.side_one
#print axioms LinkVolume.side_pos
#print axioms LinkVolume.Core.radius
#print axioms LinkVolume.Core.gauge_cost

end LinkVolume
end
