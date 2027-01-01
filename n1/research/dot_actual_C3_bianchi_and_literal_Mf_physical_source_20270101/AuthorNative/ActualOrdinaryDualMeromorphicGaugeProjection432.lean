import ActualOrdinaryDualMeromorphicPrincipal432
import ActualHistoryRankOneGaugeRows432
import ActualHistoryExteriorD2D1432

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

private theorem actualDualD1CoeffAnti432(I:HistFace 2)(j a:Fin 4):
    actualHistD1Coeff432 I j a= -actualHistD1Coeff432 I a j:=by
  revert I j a
  decide

theorem actualDualDqZero432 (p:HistMomentum):histD1 p*actualDualQCol432 p=0:=by
  classical
  ext I j
  simp only [Matrix.mul_apply,Matrix.zero_apply,actualHistD1CoeffRead432,actualDualQCol432,Finset.sum_mul]
  let P:=fun a b:Fin 4=>(actualHistD1Coeff432 I a b:ℂ)*histQ p b*histQ p a
  change (∑a:Fin 4,∑b:Fin 4,P a b)=0
  have h (a b:Fin 4):P a b= -P b a:=by
    unfold P
    rw [actualDualD1CoeffAnti432 I a b,Int.cast_neg]
    ring
  have hh:(∑a:Fin 4,∑b:Fin 4,P a b)= -(∑a:Fin 4,∑b:Fin 4,P a b):=by
    calc
      _=∑a:Fin 4,∑b:Fin 4,-P b a:=by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_congr rfl (fun b _=>h a b)
      _= -(∑a:Fin 4,∑b:Fin 4,P b a):=by simp only [Finset.sum_neg_distrib]
      _=_:=by rw [Finset.sum_comm]
  linear_combination hh / 2

theorem actualDualqstarDstarZero432 (p:HistMomentum):
    actualDualQStarRow432 p*histD1star p=0:=by
  have h:=congrArg Matrix.transpose (actualDualDqZero432 (-p))
  rw [Matrix.transpose_mul,Matrix.transpose_zero] at h
  exact h

theorem actualDualRankKG432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hG:∀i,S.Gmer p i≠0):
    actualHistRankOneK432 S p*actualHistGmerDiag432 S p=
      1-(actualHistoryMerRho432 S p)⁻¹ • (actualDualGqCol432 S p*actualDualQStarRow432 p):=by
  ext i j
  rw [actualHistGmerDiag432,Matrix.mul_diagonal,actualHistRankOneKG432 S p hG]
  simp only [Matrix.one_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,
    Fintype.sum_unique,actualDualGqCol432,actualDualQStarRow432,smul_eq_mul]
  ring

theorem actualDualRankGK432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hG:∀i,S.Gmer p i≠0)(hr:actualHistoryMerRho432 S p≠0):
    actualHistGmerDiag432 S p*actualHistRankOneK432 S p=
      1-(actualHistoryMerRho432 S p)⁻¹ • (actualDualQCol432 p*actualDualqGRow432 S p):=by
  ext i j
  rw [actualHistGmerDiag432,Matrix.diagonal_mul]
  by_cases h:i=j
  · subst j
    simp only [actualHistRankOneK432,
      Matrix.one_apply,if_true,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,
      Fintype.sum_unique,actualDualQCol432,actualDualqGRow432,smul_eq_mul]
    field_simp [hG i,hr] <;> ring
  · simp only [actualHistRankOneK432,
      Matrix.one_apply,h,if_false,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,
      Fintype.sum_unique,actualDualQCol432,actualDualqGRow432,smul_eq_mul]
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
    simp only [Matrix.mul_assoc]
  rw [h,actualDualKGOnDstar432 S p hK hG,sub_self]

theorem actualDualMerPiComplementRight432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hK:actualHistCurvatureK432 S p=actualHistRankOneK432 S p)
    (hG:∀i,S.Gmer p i≠0)(hr:actualHistoryMerRho432 S p≠0):
    (1-actualOrdinaryMerPi432 S p)*(actualRegularHsymbol S p*histD1 p)=0:=by
  rw [Matrix.sub_mul,Matrix.one_mul]
  have h:actualOrdinaryMerPi432 S p*(actualRegularHsymbol S p*histD1 p)=
      actualRegularHsymbol S p*(histD1 p*(actualHistGmerDiag432 S p*actualHistCurvatureK432 S p)):=by
    unfold actualOrdinaryMerPi432 actualHistCurvatureK432
    simp only [Matrix.mul_assoc]
  rw [h,actualDualDGK432 S p hK hG hr,sub_self]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDualMerPiComplementLeft432
#print axioms Step17Source.Occupied.HardTwo.actualDualMerPiComplementRight432
