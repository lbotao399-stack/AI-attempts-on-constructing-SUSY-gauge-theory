import PairedWords.Combination

/-! Integrate the entire complex quadratic form, with the reflected coefficient conjugated. -/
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
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]

def quadratic (c : I → ℂ) (M : I → I → ℂ) : ℂ :=
  ∑ i, ∑ j, star (c i) * c j * M i j

variable [NeZero n]

theorem point_form (P : ∀ i, Poly n a (J i)) (c : I → ℂ)
    (β u m : ℝ) (U : Config n) :
    integrand (combinePoly P c) (combinePoly P c) β u m U =
    quadratic c (fun i j => integrand (P i) (P j) β u m U) := by
  simp only [integrand,matrixValue,pairedValue,front_combine,rear_combine,quadratic]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.sum_mul,map_sum,smul_mul_assoc,mul_smul_comm,
    map_smul,smul_eq_mul,Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def entries (P : ∀ i, Poly n a (J i)) (β u m : ℝ) (i j : I) : ℂ :=
  pairedIntegral (P i) (P j) β u m

theorem integrated_form {P : ∀ i, Poly n a (J i)} (hp : ∀ i, (P i).Regular) (c : I → ℂ)
    (β u m : ℝ) :
    pairedIntegral (combinePoly P c) (combinePoly P c) β u m =
    quadratic c (entries P β u m) := by
  have h (i j) : Integrable
      (fun U => star (c i) * c j * integrand (P i) (P j) β u m U) (linkMeasure n) :=
    (integrable_read (hp i) (hp j) β u m).const_mul _
  rw [pairedIntegral]
  simp_rw [point_form,quadratic]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => h i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => h i j)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem gram_form {P : ∀ i, Poly n a (J i)} (hp : ∀ i, Admitted (P i))
    (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) (c : I → ℂ) :
    ∃ t : ℝ, 0 ≤ t ∧ quadratic c (entries P β u m) = (t : ℂ) := by
  rw [← integrated_form (fun i => (hp i).bounded)]
  exact nonnegative (combine_admit hp c) hn hb hu m

#print axioms PairedWords.quadratic
#print axioms PairedWords.point_form
#print axioms PairedWords.entries
#print axioms PairedWords.integrated_form
#print axioms PairedWords.gram_form

end PairedWords
end
