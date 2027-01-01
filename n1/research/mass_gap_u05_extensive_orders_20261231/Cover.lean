import LinkVolume.Cells
import LinkVolume.Diameter

/-! An explicit finite cover of a positive patch by translates of the same fundamental chord ball. -/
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

def linkBall (δ : ℝ) : Set SU2 := {u | ‖1-fundamental u‖ ≤ δ}

theorem ball_measurable (δ : ℝ) : MeasurableSet (linkBall δ) :=
  measurableSet_le ((continuous_const.sub fundamental_continuous).norm.measurable)
    measurable_const

theorem cap_cover (p : 0 < δ) :
    ∃ f : (Fin 3 → Fin (bins δ)) → SU2,
      cap ⊆ ⋃ j, (fun v : SU2 => (f j)⁻¹*v) ⁻¹' linkBall δ := by
  have sel (j : Fin 3 → Fin (bins δ)) :
      ∃ u : SU2, ∀ v ∈ cap, cell p v = j → u⁻¹*v ∈ linkBall δ := by
    by_cases h : ∃ u ∈ cap, cell p u = j
    · obtain ⟨u,a,b⟩ := h
      exact ⟨u,fun _ z w => in_ball p.le a z (cell_width p (b.trans w.symm))⟩
    exact ⟨1,fun v a b => (h ⟨v,a,b⟩).elim⟩
  choose f hf using sel
  exact ⟨f,fun v a => Set.mem_iUnion.mpr ⟨cell p v,hf _ v a rfl⟩⟩

theorem counting (p : 0 < δ) :
    gaugeHaar.real cap ≤ (bins δ:ℝ)^3 * gaugeHaar.real (linkBall δ) := by
  obtain ⟨f,h⟩ := cap_cover p
  apply (measureReal_mono h).trans
  apply (measureReal_iUnion_fintype_le _).trans_eq
  simp [measureReal_def,measure_preimage_mul,Fintype.card_fun]

#print axioms LinkVolume.linkBall
#print axioms LinkVolume.ball_measurable
#print axioms LinkVolume.cap_cover
#print axioms LinkVolume.counting

end LinkVolume
end
