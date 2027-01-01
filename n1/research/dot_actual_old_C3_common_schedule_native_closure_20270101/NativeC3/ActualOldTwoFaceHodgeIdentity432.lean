import ActualOldTwoFaceWedgeAnticommutator432
import ActualOldSignedOneFormAction432
import ActualHistoryC3HodgeIdentity432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
theorem actualOldTwoFaceHodgeIdentity432 (p:HistMomentum):
    histD1 p*(histD1 p)ᴴ+(histDnext 2 p)ᴴ*histDnext 2 p=
      (actualHistQNormSq432 p:ℂ) • (1:Matrix HistTwo HistTwo ℂ):=by
  have hD:histD1 p*(histD1 p)ᴴ=histDnext 1 p*(histDnext 1 p)ᴴ:=by
    ext I K
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [←Equiv.sum_comp actualOldSingletonFaceEquiv432
      (fun J:HistFace 1=>histDnext 1 p I J*star (histDnext 1 p K J))]
    rfl
  rw [hD,actualHistWedgeAdjointCoeff432 1 p,actualHistWedgeAdjointCoeff432 2 p]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,←Finset.sum_add_distrib,←smul_add]
  have h(a:Fin 4):histDnext 1 p*actualOldExteriorInsertionTranspose432 1 a+
      actualOldExteriorInsertionTranspose432 2 a*histDnext 2 p=
        histQ p a • (1:Matrix HistTwo HistTwo ℂ):=
    actualOldTwoFaceWedgeAnticommutator432 (histQ p) a
  simp_rw [h,smul_smul]
  rw [←Finset.sum_smul]
  congr 1
  unfold actualHistQNormSq432
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  have h:=Complex.normSq_eq_conj_mul_self (z:=histQ p a)
  rw [Complex.normSq_eq_norm_sq] at h
  push_cast at h
  exact h.symm
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldTwoFaceHodgeIdentity432
