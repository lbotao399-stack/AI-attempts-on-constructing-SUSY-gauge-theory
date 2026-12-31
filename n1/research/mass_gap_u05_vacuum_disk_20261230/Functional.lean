import SeaDisk.AllOrders
import BoundaryWords.FreeExpansion

/-! The signed monomial hypothesis bounds the actual linear functional on the free algebra with the polynomial source weight. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SourceWellDefinedU01
open TwistedVacuum PairedWords
variable {P : Config n → Obs n}
variable {S : Config n → Op n} {L : ℝ}
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N l c j : ℕ} {M F : ℕ → ℝ}
open LatticeDag.Ordered
variable {w : List (Slot n)} {h : ℕ} {T : Obs n}

def reading (n : ℕ) [NeZero n] (β : ℝ) : Obs n →ₗ[ℂ] ℂ where
  toFun T := expect β 0 (fun _ => T)
  map_add' T R := expect_add β 0 (good_const T) (good_const R)
  map_smul' c T := expect_smul β 0 c (fun _ => T)

theorem from_letters (q : ∀ v : List (Slot n),
    ‖expect β 0 (fun _ => mon v)‖ ≤ ((Real.sqrt m)⁻¹)^v.length) (T : Obs n) :
    ‖reading n β T‖ ≤ weighted m T := by
  conv_lhs => rw [coeff_expansion T,map_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_smul,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (q _) (norm_nonneg _)

theorem inverse_weight (tr : Trajectory) (N b : ℕ) :
    (Real.sqrt ((tr.a N^b)^2))⁻¹ = scale tr N^b := by
  rw [Real.sqrt_sq (pow_nonneg (tr.a_pos _).le _),scale,inv_pow]

#print axioms SeaDisk.reading
#print axioms SeaDisk.from_letters
#print axioms SeaDisk.inverse_weight

end SeaDisk
end
