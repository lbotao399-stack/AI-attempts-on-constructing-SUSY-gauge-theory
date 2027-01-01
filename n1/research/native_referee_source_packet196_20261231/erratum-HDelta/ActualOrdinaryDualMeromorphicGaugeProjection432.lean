import ActualOrdinaryDualMeromorphicPrincipal432
import ActualHistoryRankOneGaugeRows432

/-! Actual meromorphic gauge projector algebra on the genuine sorted
face matrices. The exact rank-one K is inherited from original actual
history; no independent projection or arbitrary curvature matrix.
Source candidate, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

def actualDualQCol432 (p:HistMomentum):Matrix (Fin 4) Unit ℂ:=fun i _=>histQ p i
def actualDualQStarRow432 (p:HistMomentum):Matrix Unit (Fin 4) ℂ:=fun _ j=>histQstar p j
def actualDualGqCol432 (S:ActualDiagonalPoleSplit)(p:HistMomentum):Matrix (Fin 4) Unit ℂ:=
  fun i _=>histQ p i/S.Gmer p i
def actualDualqGRow432 (S:ActualDiagonalPoleSplit)(p:HistMomentum):Matrix Unit (Fin 4) ℂ:=
  fun _ j=>histQstar p j/S.Gmer p j

private theorem actualHistTwoCasesDual432 (I:HistFace 2):
    I=actualHistFace01_432 ∨ I=actualHistFace02_432 ∨ I=actualHistFace03_432 ∨
    I=actualHistFace12_432 ∨ I=actualHistFace13_432 ∨ I=actualHistFace23_432:=by
  revert I
  decide

theorem actualDualDqZero432 (p:HistMomentum):histD1 p*actualDualQCol432 p=0:=by
  ext I j
  rcases actualHistTwoCasesDual432 I with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Matrix.mul_apply,histD1,actualDualQCol432,Fin.sum_univ_succ,
      actualHistFace01_432,actualHistFace02_432,actualHistFace03_432,
      actualHistFace12_432,actualHistFace13_432,actualHistFace23_432,
      Finset.sum_insert,Finset.sum_singleton,Finset.filter_insert] <;> ring

theorem actualDualqstarDstarZero432 (p:HistMomentum):
    actualDualQStarRow432 p*histD1star p=0:=by
  ext i J
  rcases actualHistTwoCasesDual432 J with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Matrix.mul_apply,histD1star,histD1,actualDualQStarRow432,histQstar,
      Fin.sum_univ_succ,actualHistFace01_432,actualHistFace02_432,actualHistFace03_432,
      actualHistFace12_432,actualHistFace13_432,actualHistFace23_432,
      Finset.sum_insert,Finset.sum_singleton,Finset.filter_insert] <;> ring

theorem actualDualRankKG432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hG:∀i,S.Gmer p i≠0):
    actualHistRankOneK432 S p*actualHistGmerDiag432 S p=
      1-(actualHistoryMerRho432 S p)⁻¹ • (actualDualGqCol432 S p*actualDualQStarRow432 p):=by
  ext i j
  simp only [actualHistGmerDiag432,Matrix.mul_diagonal,actualHistRankOneKG432 S p hG,
    Matrix.one_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,
    Finset.sum_unique,actualDualGqCol432,actualDualQStarRow432,smul_eq_mul]
  ring

theorem actualDualRankGK432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hG:∀i,S.Gmer p i≠0)(hr:actualHistoryMerRho432 S p≠0):
    actualHistGmerDiag432 S p*actualHistRankOneK432 S p=
      1-(actualHistoryMerRho432 S p)⁻¹ • (actualDualQCol432 p*actualDualqGRow432 S p):=by
  ext i j
  by_cases h:i=j
  · subst j
    simp only [actualHistGmerDiag432,Matrix.diagonal_mul,actualHistRankOneK432,
      Matrix.one_apply,if_true,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,
      Finset.sum_unique,actualDualQCol432,actualDualqGRow432,smul_eq_mul]
    field_simp [hG i,hr] <;> ring
  · simp only [actualHistGmerDiag432,Matrix.diagonal_mul,actualHistRankOneK432,
      Matrix.one_apply,h,if_false,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,
      Finset.sum_unique,actualDualQCol432,actualDualqGRow432,smul_eq_mul]
    field_simp [hG i,hG j,hr] <;> ring

/-- Actual rank-one projection removals on both exact-curvature sides. -/
theorem actualDualKGOnDstar432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hK:actualHistCurvatureK432 S p=actualHistRankOneK432 S p)
    (hG:∀i,S.Gmer p i≠0):
    actualHistCurvatureK432 S p*actualHistGmerDiag432 S p*histD1star p=histD1star p:=by
  rw [hK,actualDualRankKG432 S p hG,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,
    Matrix.mul_assoc,actualDualqstarDstarZero432,Matrix.mul_zero,smul_zero,sub_zero]

theorem actualDualDGK432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hK:actualHistCurvatureK432 S p=actualHistRankOneK432 S p)
    (hG:∀i,S.Gmer p i≠0)(hr:actualHistoryMerRho432 S p≠0):
    histD1 p*(actualHistGmerDiag432 S p*actualHistCurvatureK432 S p)=histD1 p:=by
  rw [hK,actualDualRankGK432 S p hG hr,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,
    ←Matrix.mul_assoc,actualDualDqZero432,Matrix.zero_mul,smul_zero,sub_zero]

theorem actualDualMerPiComplementLeft432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hK:actualHistCurvatureK432 S p=actualHistRankOneK432 S p)
    (hG:∀i,S.Gmer p i≠0):
    histD1star p*(1-actualOrdinaryMerPi432 S p)=0:=by
  rw [Matrix.mul_sub,Matrix.mul_one]
  have h:histD1star p*actualOrdinaryMerPi432 S p=
      actualHistCurvatureK432 S p*actualHistGmerDiag432 S p*histD1star p:=by
    unfold actualOrdinaryMerPi432 actualHistCurvatureK432
    noncomm_ring
  rw [h,actualDualKGOnDstar432 S p hK hG,sub_self]

theorem actualDualMerPiComplementRight432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hK:actualHistCurvatureK432 S p=actualHistRankOneK432 S p)
    (hG:∀i,S.Gmer p i≠0)(hr:actualHistoryMerRho432 S p≠0):
    (1-actualOrdinaryMerPi432 S p)*(actualRegularHsymbol S p*histD1 p)=0:=by
  rw [Matrix.sub_mul,Matrix.one_mul]
  have h:actualOrdinaryMerPi432 S p*(actualRegularHsymbol S p*histD1 p)=
      actualRegularHsymbol S p*(histD1 p*(actualHistGmerDiag432 S p*actualHistCurvatureK432 S p)):=by
    unfold actualOrdinaryMerPi432 actualHistCurvatureK432
    noncomm_ring
  rw [h,actualDualDGK432 S p hK hG hr,sub_self]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDualMerPiComplementLeft432
#print axioms Step17Source.Occupied.HardTwo.actualDualMerPiComplementRight432
