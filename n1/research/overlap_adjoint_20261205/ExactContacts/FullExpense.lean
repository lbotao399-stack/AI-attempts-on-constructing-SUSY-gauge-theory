import ExactContacts.SourceConstant
import ExactContacts.GaugeCost
import LinkVolume.DoubleCost

/-!
# Uniform perturbation on the actual antiperiodic geometry
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Volume

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open SeaDisk BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeDag.BoundsSplit LatticeDag.Ordered LinkVolume
variable {tr : Trajectory} {i N j k m b : ℕ}
open XuGap.OriginalMeasure LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {g : Geometry} {β C r t : ℝ}

theorem vacuum_nz (g : Geometry) (a : 0 ≤ β) :
    denominator (n:=g.n) β 0 ≠ 0 := by
  have h : 0 < (denominator (n:=g.n) β 0).re :=
    XuGap.actualU2_original_denominator_positive ⟨g,1,zero_lt_one,β,a⟩
  intro e
  rwa [e,Complex.zero_re,lt_self_iff_false] at h

theorem expense_lower (g : Geometry) (a : 0 ≤ β) :
    1 ≤ gaugeMass g.n β / ‖denominator (n:=g.n) β 0‖ := by
  have h := total_cap g.even β []
  rw [total_empty g.even] at h
  exact (one_le_div (norm_pos_iff.mpr (vacuum_nz g a))).mpr h

theorem perturbation_cost :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : Geometry) (β : ℝ), 0 ≤ β → β ≤ (g.n:ℝ)^2 →
      ∀ r : ℝ, 0 ≤ r → C^(g.n^4)*r ≤ 1 →
      let x := gaugeMass g.n β / ‖denominator (n:=g.n) β 0‖
      6*x*(x*SeaDisk.loss (drift g.n 1 r)) ≤ C^(g.n^4)*r := by
  obtain ⟨D,p,u⟩ := Radial.ap_uniform
  have e := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 18) p
  refine ⟨18*D*D*64,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le e p) (by norm_num),fun g β a b r t h => ?_⟩
  exact cost p (expense_lower g a)
    ((div_le_iff₀ (norm_pos_iff.mpr (vacuum_nz g a))).mpr (u g β a b)) t h

theorem relative_half (a : 0 ≤ β) (w : 0 ≤ r)
    (h : let x := gaugeMass g.n β / ‖denominator (n:=g.n) β 0‖
         6*x*(x*SeaDisk.loss (drift g.n 1 r)) ≤ 1)
    {S : Config g.n → Op g.n} (e : SeaDisk.Near β S r) (p : Probeable β S) :
    ‖SeaDisk.partition β S - denominator (n:=g.n) β 0‖ ≤
      1/2 * ‖denominator (n:=g.n) β 0‖ := by
  let x := gaugeMass g.n β / ‖denominator (n:=g.n) β 0‖
  have k : 1 ≤ x := expense_lower g a
  have d : 0 ≤ SeaDisk.loss (drift g.n 1 r) :=
    mul_nonneg (Real.exp_nonneg _) (drift_nn _ zero_lt_one w)
  have m : 2*(x*SeaDisk.loss (drift g.n 1 r)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 6*x)
      (mul_nonneg (zero_le_one.trans k) d)).trans h
  have f := partition_cost g.even zero_lt_one le_rfl e p
  rw [unit_sea g.even] at f
  apply f.trans
  rw [← div_le_iff₀ (norm_pos_iff.mpr (vacuum_nz g a)),← div_mul_eq_mul_div]
  change x * _ ≤ _
  linarith

end ExactContacts.Volume
