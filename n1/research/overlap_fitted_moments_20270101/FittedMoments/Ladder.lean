import FittedMoments.Finite
import SeaDisk.MomentFloor

/-! Within the capacity reserve the normalized coefficients in each parity increase. The estimate holds before either limit. -/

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

variable {r : ActualU1FiniteRegulator} {j l : ℕ}

theorem smaller_slack (a : j ≤ l) (c : Slack r.geometry.n l) : Slack r.geometry.n j := by
  unfold Slack at *
  linarith [(Nat.cast_le (α:=ℝ)).mpr a]

theorem size_step (h : EvenBox r.geometry.n) (c : Slack r.geometry.n j) :
    sizeAt r j ≤ sizeAt r (j+2) := by
  simp only [sizeAt,SeaDisk.relative,Polynomial.coeff_C_mul,norm_mul,norm_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have g : (j:ℝ)+2 ≤ capacity r.geometry.n - j := by unfold Slack at c; linarith
  have e := (mul_le_mul_of_nonneg_right g (norm_nonneg _)).trans (sea_step h r.beta j)
  exact le_of_mul_le_mul_left e (by positivity)

theorem size_ladder (h : EvenBox r.geometry.n) (c : Slack r.geometry.n l)
    (a : j ≤ l) (o : j % 2 = l % 2) : sizeAt r j ≤ sizeAt r l := by
  obtain ⟨t,rfl⟩ : ∃ t, l = j+2*t := ⟨(l-j)/2,by omega⟩
  clear a o
  induction t with
  | zero => simp
  | succ t ih =>
    have b := smaller_slack (r:=r) (show j+2*t ≤ j+2*(t+1) by omega) c
    rw [show j+2*(t+1) = j+2*t+2 by omega]
    exact (ih b).trans (size_step h b)

end FittedMoments

#print axioms FittedMoments.smaller_slack
#print axioms FittedMoments.size_step
#print axioms FittedMoments.size_ladder
