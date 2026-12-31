import BoundaryWords.RealIntegral
import PairedWords.Form

/-! Reality holds for every complex linear combination, allowing arbitrary finite source mixtures. -/
noncomputable section
namespace BoundaryWords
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
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
variable {m : ℝ} {w : Config n → ℝ} {b : Bool}

theorem marked_form {P : ∀ i, Poly n a (J i)} (p : ∀ i, (P i).Regular)
    (hw : Continuous w) (c : I → ℂ) (β u m : ℝ) :
    markedPair w (combinePoly P c) (combinePoly P c) β u m =
      quadratic c (fun i j => markedPair w (P i) (P j) β u m) := by
  haveI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have h (i j) : Integrable (fun U => (w U:ℂ) *
      (star (c i) * c j * integrand (P i) (P j) β u m U)) (linkMeasure n) := by
    have e := ((tame_product hw (tame_integrand (p i) (p j) β u m)).integrable
      (linkMeasure n)).const_mul (star (c i) * c j)
    simpa only [mul_left_comm (star (c i)*c j)] using e
  rw [markedPair]
  simp_rw [point_form,quadratic,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => h i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => h i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_left_comm _ (star (c i)*c j),integral_const_mul,markedPair]

theorem marked_real (hn : EvenBox n) {P : ∀ i, Poly n a (J i)}
    (p : ∀ i, Admitted (P i)) (hw : SymmetricMark a w)
    (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) (c : I → ℂ) :
    (quadratic c (fun i j => markedPair w (P i) (P j) β u m)).im = 0 := by
  rw [← marked_form (fun i => (p i).bounded) hw.continuous]
  exact pair_real hn (combine_admit p c) hw hb hu m

#print axioms BoundaryWords.marked_form
#print axioms BoundaryWords.marked_real

end BoundaryWords
end
