import ActualOldSharpFinalKPhysicalMarkMultiplicity432
import ActualOldSharpFinalKMagnitudeReentry432

/-! Literal external complex cutoff marker on the same final
merged K basis. The failed set is the actual real physical
test; no complexification of U or owner decisions.
The factor and one genuine marked sum cost at most
(3/2)^(24m) and 24m times this. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{K:Type}[DecidableEq K]
variable [LinearOrder (SignedSlot (Slot n))]
variable (D:ActualOldStartupFlagGeometry432 (n:=n))
variable (R:ActualOldMergedSelectedKRoster432 D K)

def actualOldSharpComplexFinalKScalar432
    (η:ℝ)(z:ℂ)(U:Config n)(i:K):ℂ:=
  ∏p∈actualOldMergedKCollarRoster432 D (R.members i),
    if p∈actualOldStartupFailed432 η U then z else 1

theorem actualOldSharpComplexFinalKCount432
    (η:ℝ)(z:ℂ)(U:Config n)(i:K):
    actualOldSharpComplexFinalKScalar432 D R η z U i=
      z^(actualOldSharpFinalKMarkedFaces432 D R η U i).card:=by
  classical
  unfold actualOldSharpComplexFinalKScalar432 actualOldSharpFinalKMarkedFaces432
  rw [←Finset.prod_filter]
  simp

def actualOldSharpComplexFinalKMarkedScalar432
    (η:ℝ)(z:ℂ)(U:Config n)(i:K)(p:OldPlaquetteIndex n):ℂ:=
  if p∈actualOldSharpFinalKMarkedFaces432 D R η U i then
    ∏q∈(actualOldMergedKCollarRoster432 D (R.members i)).erase p,
      if q∈actualOldStartupFailed432 η U then z else 1
  else 0

theorem actualOldSharpComplexFinalKMarkedCount432
    (η:ℝ)(z:ℂ)(U:Config n)(i:K)(p:OldPlaquetteIndex n)
    (hp:p∈actualOldSharpFinalKMarkedFaces432 D R η U i):
    actualOldSharpComplexFinalKMarkedScalar432 D R η z U i p=
      z^((actualOldSharpFinalKMarkedFaces432 D R η U i).card-1):=by
  classical
  unfold actualOldSharpComplexFinalKMarkedScalar432
  rw [if_pos hp,←Finset.prod_filter]
  have he:((actualOldMergedKCollarRoster432 D (R.members i)).erase p).filter
      (fun q=>q∈actualOldStartupFailed432 η U)=
      (actualOldSharpFinalKMarkedFaces432 D R η U i).erase p:=by
    ext q
    simp [actualOldSharpFinalKMarkedFaces432, and_left_comm, and_assoc]
  rw [he,Finset.prod_const,Finset.card_erase_of_mem hp]

def actualOldSharpFinalKCircleCap432(i:K):ℝ:=
  (3/2:ℝ)^(24*(actualOldFinalKMergedFlags432 D R i).card)

theorem actualOldSharpFinalKCircleCapNonneg432(i:K):
    0≤actualOldSharpFinalKCircleCap432 D R i:=by
  unfold actualOldSharpFinalKCircleCap432
  positivity

theorem actualOldSharpComplexFinalKScalarBound432
    (η:ℝ)(z:ℂ)(hz:‖z‖≤3/2)(U:Config n)(i:K):
    ‖actualOldSharpComplexFinalKScalar432 D R η z U i‖≤
      actualOldSharpFinalKCircleCap432 D R i:=by
  rw [actualOldSharpComplexFinalKCount432,norm_pow]
  unfold actualOldSharpFinalKCircleCap432
  exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
    (pow_le_pow_right₀ (by norm_num) (actualOldSharpFinalKMarkedFaceCard432 D R η U i))

theorem actualOldSharpComplexFinalKMarkedBound432
    (η:ℝ)(z:ℂ)(hz:‖z‖≤3/2)(U:Config n)(i:K)(p:OldPlaquetteIndex n):
    ‖actualOldSharpComplexFinalKMarkedScalar432 D R η z U i p‖≤
      actualOldSharpFinalKCircleCap432 D R i:=by
  by_cases hp:p∈actualOldSharpFinalKMarkedFaces432 D R η U i
  · rw [actualOldSharpComplexFinalKMarkedCount432 D R η z U i p hp,norm_pow]
    unfold actualOldSharpFinalKCircleCap432
    exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
      (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans
        (actualOldSharpFinalKMarkedFaceCard432 D R η U i)))
  · simp only [actualOldSharpComplexFinalKMarkedScalar432,if_neg hp,norm_zero]
    exact actualOldSharpFinalKCircleCapNonneg432 D R i

theorem actualOldSharpComplexFinalKBasisBound432
    (η:ℝ)(z:ℂ)(hz:‖z‖≤3/2)(U:Config n)(i:K)
    (B:OldInheritedExt432 n)(A:Finset (SignedSlot (Slot n))):
    ‖actualOutputCoefficient A (actualOldSharpComplexFinalKScalar432 D R η z U i • B)‖≤
      actualOldSharpFinalKCircleCap432 D R i*‖actualOutputCoefficient A B‖:=by
  rw [actualOutputCoefficient_smul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (actualOldSharpComplexFinalKScalarBound432 D R η z hz U i) (norm_nonneg _)

/-- Sum only genuine marked positive physical faces, without
introducing a distinct operator/owner or new exterior base. -/
theorem actualOldSharpComplexFinalKMarkedBasisSum432
    (η:ℝ)(z:ℂ)(hz:‖z‖≤3/2)(U:Config n)(i:K)
    (B:OldInheritedExt432 n)(A:Finset (SignedSlot (Slot n))):
    ∑p∈actualOldSharpFinalKMarkedFaces432 D R η U i,
      ‖actualOutputCoefficient A
        (actualOldSharpComplexFinalKMarkedScalar432 D R η z U i p • B)‖≤
      (24*(actualOldFinalKMergedFlags432 D R i).card:ℕ)*
        (actualOldSharpFinalKCircleCap432 D R i*‖actualOutputCoefficient A B‖):=by
  calc
    _ ≤ ∑p∈actualOldSharpFinalKMarkedFaces432 D R η U i,
      actualOldSharpFinalKCircleCap432 D R i*‖actualOutputCoefficient A B‖:=by
      apply Finset.sum_le_sum
      intro p hp
      rw [actualOutputCoefficient_smul,norm_mul]
      exact mul_le_mul_of_nonneg_right
        (actualOldSharpComplexFinalKMarkedBound432 D R η z hz U i p) (norm_nonneg _)
    _ = ((actualOldSharpFinalKMarkedFaces432 D R η U i).card:ℝ)*
        (actualOldSharpFinalKCircleCap432 D R i*‖actualOutputCoefficient A B‖):=by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _:=mul_le_mul_of_nonneg_right
      (by exact_mod_cast actualOldSharpFinalKMarkedFaceCard432 D R η U i)
      (mul_nonneg (actualOldSharpFinalKCircleCapNonneg432 D R i) (norm_nonneg _))

end
end Step17Source.Occupied.Marked
