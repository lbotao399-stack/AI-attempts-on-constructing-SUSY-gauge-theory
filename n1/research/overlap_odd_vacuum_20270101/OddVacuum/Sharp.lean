import OddVacuum.Field
import OddVacuum.Carrier

/-! Pass from the zero-mass ordered insertion to the positive envelope pointwise. The mass power cancels before integration. -/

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
open XuGap.ActualU2GaugeMass LatticeDag.Exchange
namespace OddVacuum

variable (r : ActualU1FiniteRegulator) {A : Insertion r.geometry.n} (U : r.gaugeConfig)
    {d j : ℕ}

theorem before_cancel (a : gaugeDensity r.beta U ≠ 0) (A : Insertion r.geometry.n)
    {m : ℝ} (p : 0 < m) (b : m ≤ 1) :
    ‖OrderedIndex.density r A U‖ ≤ seaDensity r.beta m U * weighted m (order (A U)) := by
  have e : berezin U 0 (order (A U)) =
      berezinOf (charge*overlap U) (order (A U)) := on_original (fun _ => order (A U)) U
  rw [OrderedIndex.density,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gauge_density_nonnegative r.beta U),seaDensity,mul_assoc,e]
  exact mul_le_mul_of_nonneg_left (sharp_env r.geometry.even a p b _) (gauge_density_nonnegative _ _)

theorem after_cancel (a : gaugeDensity r.beta U ≠ 0) (e : A U ∈ room r.geometry.n d)
    (b : d ≤ 6*j) {m L : ℝ} (p : 0 < m) (u : m ≤ 1)
    (h : seaDensity r.beta m U ≤ L * m^j) :
    ‖OrderedIndex.density r A U‖ ≤ L * (((2*j).factorial:ℝ) * totalCoeffs (A U)) := by
  have q : 0 ≤ L :=
    nonneg_of_mul_nonneg_left ((sea_pos _ _ _).trans h) (pow_pos p _)
  refine (before_cancel r U a A p u).trans ?_
  refine (mul_le_mul_of_nonneg_right h (weighted_pos _ _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_cancel p u (slots e b)) q

end OddVacuum

#print axioms OddVacuum.before_cancel
#print axioms OddVacuum.after_cancel
