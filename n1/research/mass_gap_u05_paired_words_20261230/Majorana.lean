import PairedWords.Ordered
import PairedWords.Plane

/-! Bounded gauge-invariant physical observables of either Majorana field. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {J K : Type} [Fintype J] [Fintype K]
variable [NeZero n]

structure Supported (b : Bool) (O : Observable n a J) : Prop where
  links : ∀ j, Interior a (O.coeff j)
  finite : ∀ j, Measurable (O.coeff j) ∧ ∃ C : ℝ, ∀ U, ‖O.coeff j U‖ ≤ C
  gaugeLaw : ∀ (F : Fermions (Slot n) (Carrier (Slot n))), Filled F occupation →
    ∀ (g : Site n → SU2) (U : Config n),
      ordered F b O (gauge ∅ g U) = ordered (rebase F (gaugeFrame g)) b O U

theorem admits {b : Bool} {O : Observable n a J} (h : Supported b O) : Admitted (embed b O) := by
  refine ⟨h.links,h.finite,?_⟩
  intro F hf g U
  rw [front_ordered,front_ordered,h.gaugeLaw F hf]

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [NormedAlgebra ℝ A] [IsScalarTower ℝ ℂ A] [NormOneClass A] [CompleteSpace A]

def physicalIntegral (b : Bool) (P : Observable n a J) (Q : Observable n a K)
    (F : Fermions (Slot n) A) (β u m : ℝ) : ℂ :=
  ∫ U, (gaugeDensity β U : ℂ) * F.vacuum
    ((reversed F b P U * ordered F b Q U) * heat F (wilsonH U) u m) ∂linkMeasure n

theorem physical_eq (b : Bool) (P : Observable n a J) (Q : Observable n a K)
    {F : Fermions (Slot n) A} (hf : Filled F occupation) (β u m : ℝ) :
    physicalIntegral b P Q F β u m = pairedIntegral (embed b P) (embed b Q) β u m := by
  rw [← plane_eq _ _ hf]
  simp only [physicalIntegral,plane,rear_reversed F hf,front_ordered]

theorem majorana_positive {b : Bool} {O : Observable n a J} (h : Supported b O)
    (hn : EvenBox n) {F : Fermions (Slot n) A} (hf : Filled F occupation)
    {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ physicalIntegral b O O F β u m = (t : ℂ) := by
  rw [physical_eq _ _ _ hf]
  exact nonnegative (admits h) hn hb hu m

#print axioms PairedWords.Supported
#print axioms PairedWords.admits
#print axioms PairedWords.physicalIntegral
#print axioms PairedWords.physical_eq
#print axioms PairedWords.majorana_positive

end PairedWords
end
