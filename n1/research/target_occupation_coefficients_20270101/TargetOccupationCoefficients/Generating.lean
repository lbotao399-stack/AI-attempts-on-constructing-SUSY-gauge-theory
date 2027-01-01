import TargetOccupationCoefficients.Uniform

/-! The uniform mass polynomial is the generating function of the actual centered insertions at fixed links. -/

namespace TargetOccupationCoefficients
open YM.CF Filter
open Paper hiding factors word
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
open TargetDistinctPairContacts
open Polynomial
def generating (D : FieldOp N) (l : List (Slot N)) : ℂ[X] :=
  ∑ a ∈ orderedSets l, Polynomial.C (TargetDistinctPairContacts.cofactor D (word a 1)) *
    Polynomial.X ^ a.length

theorem generating_eval (D : FieldOp N) (l : List (Slot N)) (z : ℂ) :
    (generating D l).eval z =
      TargetDistinctPairContacts.cofactor D (seriesWord l z) := by
  rw [generating,eval_finsetSum,seriesWord,TargetDistinctPairContacts.cofactor,
    Finset.mul_sum,map_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_smul_comm,map_smul,smul_eq_mul,
    TargetDistinctPairContacts.cofactor,mul_div_assoc,mul_comm]

theorem generating_nonneg (cut : Paper.Lattice N) (U : GaugeField N) (g : Regular U)
    (l : List (Slot N)) (hl : l.Nodup) {z : ℝ} (h : 0 ≤ z) :
    0 ≤ (generating (overlap cut U) l).eval (z : ℂ) := by
  rw [generating,eval_finsetSum]
  apply Finset.sum_nonneg
  intro a ha
  rw [eval_mul,eval_C,eval_pow,eval_X]
  exact mul_nonneg (distinct cut U g a (sub_nodup hl ha) zero_le_one le_rfl)
    (pow_nonneg (show 0 ≤ (z : ℂ) from Complex.nonneg_iff.mpr ⟨h,rfl⟩) _)

theorem generating_eq (cut : Paper.Lattice N) (U : GaugeField N) (g : Regular U) :
    generating (overlap cut U) (roster N) = point cut U := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num)).image
    Complex.ofReal_injective.injOn).mono
  rintro _ ⟨z,⟨p,q⟩,rfl⟩
  change (generating _ _).eval (z : ℂ) = (point cut U).eval (z : ℂ)
  rw [point_real cut U g]
  have e := uniform_square cut U g p.ne'
  rw [← generating_eval] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
  · exact e
  have u := generating_nonneg cut U g _ (unique N) p.le
  rw [e] at u
  exact ((gluino_pos cut U g p q.le).not_ge (neg_nonneg.mp u)).elim

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.generating
#print axioms TargetOccupationCoefficients.generating_eval
#print axioms TargetOccupationCoefficients.generating_nonneg
#print axioms TargetOccupationCoefficients.generating_eq
