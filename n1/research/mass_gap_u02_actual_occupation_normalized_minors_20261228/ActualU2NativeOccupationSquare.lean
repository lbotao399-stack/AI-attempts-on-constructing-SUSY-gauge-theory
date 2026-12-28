import XuGap.ActualU2NativeOccupationMatrix
import XuGap.ActualU2IndividualOccupationRead
import XuGap.ActualU2OccupationMinorRead
namespace XuGap.ActualU2NativeOccupationSquare
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2PairParticleHole
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicRowDilation
open ActualU2NativeQuaternionicBasis ActualU2QuaternionicBasis ActualU2NativeOccupationMatrix
open ActualU2OccupationSubsetCoefficient ActualU2LabeledOccupationPolynomial ActualU2PairedMinorPositive
open ActualU2GramPfWedgeExpansion ActualU2QuaternionicGramPf
open ActualU2ComplexOccupationPolynomial ActualU2IndividualOccupationRead ActualU2RestrictedSquareCoefficient
open MvPolynomial
variable {n:ℕ} [NeZero n]
/-- Exact occupied projection polynomial Square, before any gauge averaging:
every untested complete line in fixed is occupied twice, every other untested
line absent, and each tested line occurs once between the two replicas. -/
theorem native_occupation_minor_square (U:Config n) (L:List (Euc n×Euc n))
    (hL:GoodPairs nativeAntiunitary (occupiedRange U) L)
    (tested fixed:Finset (Fin (pairCount n))) (hd:Disjoint tested fixed):
    (∑ S:Finset (PairIndex (pairCount n)),if S.card=Fintype.card (PairIndex L.length) ∧
        selectedPairExponent S=requiredExponent tested fixed then individualOccupationWeight (nativeOccupiedMatrix L) S else 0)=
      ∑ A∈(Finset.univ.filter fun A:Finset (Fin (pairCount n))=>A\tested=fixed),
        pairedOccupationCoefficient (nativeOccupiedMatrix L) A*
        pairedOccupationCoefficient (nativeOccupiedMatrix L) (fixed∪(tested\A)) := by
  rw [←complex_occupation_coefficient_read,←occupation_polynomial_square _ (native_occupied_matrix_quaternionic U L hL),
    paired_occupation_square_restricted _ tested fixed hd]
theorem native_paired_occupation_nonnegative (U:Config n) (L:List (Euc n×Euc n))
    (hL:GoodPairs nativeAntiunitary (occupiedRange U) L) (A:Finset (Fin (pairCount n))):
    0≤pairedOccupationCoefficient (nativeOccupiedMatrix L) A :=
  paired_occupation_coeff_nonnegative _ (native_occupied_matrix_quaternionic U L hL) _
theorem native_occupation_probability_normalized (U:Config n) (L:List (Euc n×Euc n))
    (hL:GoodPairs nativeAntiunitary (occupiedRange U) L):
    ∑ A:Finset (Fin (pairCount n)),pairedOccupationCoefficient (nativeOccupiedMatrix L) A=1 := by
  have hp:=occupationPoly_eval (nativeOccupiedMatrix L) (native_occupied_matrix_quaternionic U L hL) (fun _=>1)
  have hG:gramWeighted (nativeOccupiedMatrix L) (fun _=>1)=1 := by
    unfold gramWeighted weightedPairs
    rw [Matrix.diagonal_one,Matrix.mul_one,native_occupation_isometry U L hL]
  rw [hG,Matrix.one_mul,pairPf_J] at hp
  rw [occupation_as_pairedPolynomial,ActualU2SquareCoefficient.pairedPolynomial,map_sum] at hp
  simpa [eval_monomial,Finsupp.prod] using hp
#print axioms native_occupation_probability_normalized
#print axioms native_occupation_minor_square
#print axioms native_paired_occupation_nonnegative
end
end XuGap.ActualU2NativeOccupationSquare
