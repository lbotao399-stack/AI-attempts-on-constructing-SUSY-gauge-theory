import LinkVolume.FourChords
import LinkVolume.PlaquetteCount

/-! Absolute gauge envelopes on the full link space and on the product neighborhood. The large common exponential can be cancelled. -/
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

theorem gauge_upper (a : 0 ≤ β) (U : Config n) :
    gaugeDensity β U ≤ (Real.exp β)^(6*n^4) := by
  rw [← faces_const]
  apply faces_mono (w:=fun x μ ν => plaquetteWeight β (plaquette U x μ ν))
  · exact fun _ _ _ => mul_nonneg (Real.exp_nonneg _) (collar_nonnegative _)
  intro x μ ν
  rw [← plaquette_group_matrix]
  exact face_upper a _

theorem gauge_lower_raw (p : 0 ≤ c) (core : ∀ P : Mat2, ‖1-P‖ ≤ ε → c ≤ collar P)
    (a : 0 ≤ β) (b : 4*δ ≤ ε) (e : near U δ) :
    (Real.exp (β-8*β*δ^2)*c)^(6*n^4) ≤ gaugeDensity β U := by
  rw [← faces_const]
  apply faces_mono (v:=fun x μ ν => plaquetteWeight β (plaquette U x μ ν))
  · exact fun _ _ _ => mul_nonneg (Real.exp_nonneg _) p
  intro x μ ν
  have t := four_chords e x μ ν
  rw [← plaquette_group_matrix] at t ⊢
  exact face_window a p (core _ (t.trans b)) t

theorem gauge_lower (p : 0 ≤ c) (core : ∀ P : Mat2, ‖1-P‖ ≤ ε → c ≤ collar P)
    (a : 0 ≤ β) (b : 4*δ ≤ ε) (e : near U δ) (s : 8*β*δ^2 ≤ 1) :
    (Real.exp β * (Real.exp (-1)*c))^(6*n^4) ≤ gaugeDensity β U := by
  apply le_trans _ (gauge_lower_raw p core a b e)
  rw [← mul_assoc,← Real.exp_add]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith)) p) _

#print axioms LinkVolume.gauge_upper
#print axioms LinkVolume.gauge_lower_raw
#print axioms LinkVolume.gauge_lower

end LinkVolume
end
