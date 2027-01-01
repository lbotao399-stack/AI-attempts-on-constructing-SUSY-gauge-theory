import BoundaryWords.OneSite
import LinkVolume.VolumeCost

/-! The stipulated one-loop running law lies inside the finite-size coupling window at every fixed physical side. -/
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
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {i N j l m d b : ℕ}

theorem size_factor (tr : Trajectory) (i N : ℕ) :
    (tr.size i N:ℝ) = tr.side i * scale tr N := by
  rw [scale,← tr.lattice_side i N,mul_assoc,mul_inv_cancel₀ (tr.a_pos N).ne',mul_one]

theorem coupling_linear (tr : Trajectory) (i : ℕ) :
    ∃ C : ℝ, ∀ᶠ N in atTop, tr.β i N ≤ C * scale tr N := by
  let C := 3/Real.pi^2 + 1
  have hx : (3:ℝ)/Real.pi^2 < C := by dsimp [C]; linarith
  have p : 0 < C := by dsimp [C]; positivity
  refine ⟨C,?_⟩
  filter_upwards [(tr.β_run i).eventually (gt_mem_nhds hx),scale_ge tr 2] with N a b
  have v := Real.log_pos (show 1 < scale tr N by linarith)
  have t : tr.β i N / Real.log (scale tr N) < C := by
    simpa only [scale,one_div] using a
  apply ((div_lt_iff₀ v).mp t).le.trans
  exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (scale_pos tr N)).trans
    (by linarith)) p.le

theorem coupling_window (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, tr.β i N ≤ (tr.size i N:ℝ)^2 := by
  obtain ⟨C,h⟩ := coupling_linear tr i
  have t := side_strict tr i
  filter_upwards [h,scale_ge tr (C/tr.side i^2)] with N hb s
  have a := (div_le_iff₀ (sq_pos_of_pos t)).mp s
  rw [size_factor]
  exact hb.trans ((mul_le_mul_of_nonneg_right a (scale_pos tr N).le).trans_eq (by ring))

#print axioms LinkVolume.size_factor
#print axioms LinkVolume.coupling_linear
#print axioms LinkVolume.coupling_window

end LinkVolume
end
