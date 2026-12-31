import OddVacuum.Residual

/-! Domination at the original gauge measure. The auxiliary mass does not enter the integral. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
namespace OddVacuum

variable (r : ActualU1FiniteRegulator) {A : Insertion r.geometry.n} {d j : ℕ} {B : ℝ}

theorem normalized {F : Config r.geometry.n → ℂ} {L : ℝ}
    (h : Integrable F (linkMeasure r.geometry.n))
    (f : ∀ U, ‖F U‖ ≤ L * entries (SeaDisk.density r.beta U) j) :
    ‖(∫ U, F U ∂linkMeasure r.geometry.n) / denominator (n:=r.geometry.n) r.beta 0‖ ≤
      L * ‖(SeaDisk.relative r.geometry.n r.beta).coeff j‖ := by
  have I : Integrable (fun U : Config r.geometry.n =>
      entries (SeaDisk.density r.beta U) j) (linkMeasure r.geometry.n) :=
    (coefficient_integrable (density_degree r.beta) (nodes r.geometry.n r.beta) j).re
  have s : ‖∫ U, F U ∂linkMeasure r.geometry.n‖ ≤
      L * ‖(sea r.geometry.n r.beta).coeff j‖ := by
    rw [coeff_absolute r.geometry.even]
    change _ ≤ L * ∫ U, entries (SeaDisk.density r.beta U) j ∂linkMeasure r.geometry.n
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono h.norm (I.const_mul L) ?_)
    exact f
  rw [norm_div,SeaDisk.relative,Polynomial.coeff_C_mul,norm_mul,norm_inv]
  refine (div_le_div_of_nonneg_right s (norm_nonneg _)).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

theorem integrated (hn : EvenBox r.geometry.n) (o : Odd j) (c : Slack r.geometry.n j)
  (g : A ∈ LatticeDag.Compact.Good r.geometry.n)
  (e : ∀ U, A U ∈ room r.geometry.n d) (b : d ≤ 6*j)
  (u : ∀ U, totalCoeffs (A U) ≤ B) :
  ‖bad r A‖ ≤ cost j * B * ‖(SeaDisk.relative r.geometry.n r.beta).coeff j‖ := by
  apply normalized r (exceptional_integrable r g)
  intro U
  exact (pointwise r U hn o c (e U) b).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (u U) (cost_pos j).le)
    (entries_nn (density_bright r.geometry.even r.beta U) j))

theorem complement (hn : EvenBox r.geometry.n) (o : Even j) (c : Slack r.geometry.n j)
  (g : A ∈ LatticeDag.Compact.Good r.geometry.n)
  (e : ∀ U, A U ∈ room r.geometry.n d) (b : d ≤ 6*j)
  (u : ∀ U, totalCoeffs (A U) ≤ B) :
  ‖OrderedIndex.average r A - bad r A‖ ≤ cost j * B * ‖(SeaDisk.relative r.geometry.n r.beta).coeff j‖ := by
  change ‖(∫ U, OrderedIndex.density r A U ∂linkMeasure r.geometry.n) /
    denominator (n:=r.geometry.n) r.beta 0 - bad r A‖ ≤ _
  have p := density_integrable r g
  have a := exceptional_integrable r g
  rw [bad,← sub_div,← integral_sub p a]
  apply normalized r (p.sub a)
  intro U
  exact (pointwise_even r U hn o c (e U) b).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (u U) (cost_pos j).le)
    (entries_nn (density_bright r.geometry.even r.beta U) j))

end OddVacuum

#print axioms OddVacuum.normalized
#print axioms OddVacuum.integrated
#print axioms OddVacuum.complement
