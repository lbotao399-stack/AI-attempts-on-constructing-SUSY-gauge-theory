import LinkVolume.Cover

/-! A lower bound with the SU(2) dimension three per link. The product uses the original Haar probability on all links. -/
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

theorem ball_lower (p : 0 < δ) (d : δ ≤ 1) :
    gaugeHaar.real cap * (δ/17)^3 ≤ gaugeHaar.real (linkBall δ) := by
  have h := (counting p).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (bins_bound p d) 3) measureReal_nonneg)
  apply (mul_le_mul_of_nonneg_right h (show 0 ≤ (δ/17)^3 by positivity)).trans_eq
  field_simp

def box (n : ℕ) (δ : ℝ) : Set (Config n) :=
  Set.pi Set.univ (fun _ : Link n => linkBall δ)

omit [NeZero n] in
theorem in_box : U ∈ box n δ ↔ near U δ := by
  simp only [box,Set.mem_pi,Set.mem_univ,forall_true_left,linkBall,Set.mem_setOf_eq,near]

theorem measurable_box (n : ℕ) (δ : ℝ) : MeasurableSet (box n δ) :=
  MeasurableSet.pi Set.finite_univ.countable (fun _ _ => ball_measurable δ)

theorem box_mass (n : ℕ) (δ : ℝ) :
    (linkMeasure n).real (box n δ) = gaugeHaar.real (linkBall δ) ^ (4*n^4) := by
  have h : Fintype.card (Link n) = 4*n^4 := by simp [Link,Site]; ring
  rw [measureReal_def,linkMeasure,box,Measure.pi_pi,Finset.prod_const,
    Finset.card_univ,h,ENNReal.toReal_pow]
  rfl

theorem box_lower (n : ℕ) (p : 0 < δ) (d : δ ≤ 1) :
    (gaugeHaar.real cap * (δ/17)^3)^(4*n^4) ≤ (linkMeasure n).real (box n δ) := by
  rw [box_mass]
  exact pow_le_pow_left₀ (mul_nonneg measureReal_nonneg (by positivity)) (ball_lower p d) _

#print axioms LinkVolume.ball_lower
#print axioms LinkVolume.box
#print axioms LinkVolume.in_box
#print axioms LinkVolume.measurable_box
#print axioms LinkVolume.box_mass
#print axioms LinkVolume.box_lower

end LinkVolume
end
