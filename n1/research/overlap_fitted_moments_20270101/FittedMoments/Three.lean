import FittedMoments.Occupation

/-! A homogeneous inequality on orders 0, j and j+1. The normalization cancels even if the three readings are conditioned on their union. -/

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
open LatticeDag.Compact LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Xi
open LatticeGap.Xi
open OddVacuum
namespace FittedMoments

variable {r : ActualU1FiniteRegulator} {m t : ℝ} {j : ℕ}

def comparison (j : ℕ) (m e a b : ℝ) : Prop :=
  (e * m^(j+1) + b)^j * a ≤ (e*m^(j+1))^j * (e*m^j)

theorem rescale (j : ℕ) (m e a b : ℝ) (p : 0 < t) :
    comparison j m (t*e) (t*a) (t*b) ↔ comparison j m e a b := by
  unfold comparison
  rw [mul_assoc t e,← mul_add,mul_pow,mul_pow t (e*m^(j+1)),mul_assoc t e]
  have h : 0 < t^j*t := by positivity
  rw [mul_mul_mul_comm (t^j) _ t, mul_mul_mul_comm (t^j) ((e * m^(j+1))^j) t]
  exact ⟨fun g => le_of_mul_le_mul_left g h,fun g => mul_le_mul_of_nonneg_left g h.le⟩

theorem three (r : ActualU1FiniteRegulator) (p : 0 < m) (j : ℕ) :
    comparison j m (atom r m 0) (atom r m j) (atom r m (j+1)) ↔ adjacent r j j ≤ 1 := by
  have e : 0 < atom r m 0 := (atoms r p.le).2.2
  let u := atom r m 0 * m^(j+1)
  let v := atom r m 0 * m^j
  have h : 0 < u^j*v := by unfold u v; positivity
  unfold comparison
  rw [atom_formula r m j,atom_formula r m (j+1)]
  change (u+u*sizeAt r (j+1))^j * (v*sizeAt r j) ≤ u^j*v ↔ _
  rw [show u + u * sizeAt r (j+1) = u * (1 + sizeAt r (j+1)) by ring, mul_pow, mul_mul_mul_comm]
  conv_lhs => rhs; rw [← mul_one (u^j * v)]
  exact ⟨fun g => le_of_mul_le_mul_left g h,fun g => mul_le_mul_of_nonneg_left g h.le⟩

end FittedMoments

#print axioms FittedMoments.rescale
#print axioms FittedMoments.three
