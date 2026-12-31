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

private theorem actualDualD1CoeffPairLocal432 (I:HistFace 2)(a b j k:Fin 4)
    (hI:I.val={a,b})(hab:a<b):
    actualHistD1Coeff432 I j k =
      (if j=b ∧ k=a then 1 else if j=a ∧ k=b then -1 else 0):=by
  revert I a b j k
  decide

private theorem actualDualD1PairLocal432 (p:HistMomentum)(I:HistFace 2)(a b j:Fin 4)
    (hI:I.val={a,b})(hab:a<b):
    histD1 p I j=if j=b then histQ p a else if j=a then -histQ p b else 0:=by
  classical
  rw [actualHistD1CoeffRead432]
  simp_rw [actualDualD1CoeffPairLocal432 I a b j _ hI hab]
  by_cases hjb:j=b
  · simp [hjb,hab.ne.symm]
  · by_cases hja:j=a
    · simp [hjb,hja,hab.ne]
    · simp [hjb,hja,hab.ne]

theorem actualDualDqZero432 (p:HistMomentum):histD1 p*actualDualQCol432 p=0:=by
  ext I j
  have h (I:HistFace 2) (a b:Fin 4)(hI:I.val={a,b})(hab:a<b):
      (histD1 p*actualDualQCol432 p) I j=0:=by
    simp only [Matrix.mul_apply,actualDualQCol432,actualDualD1PairLocal432 p I a b _ hI hab]
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_succ] at hab ⊢ <;> ring
  rcases actualHistTwoCasesDual432 I with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h _ 0 1 rfl (by decide)
  · exact h _ 0 2 rfl (by decide)
  · exact h _ 0 3 rfl (by decide)
  · exact h _ 1 2 rfl (by decide)
  · exact h _ 1 3 rfl (by decide)
  · exact h _ 2 3 rfl (by decide)

theorem actualDualqstarDstarZero432 (p:HistMomentum):
    actualDualQStarRow432 p*histD1star p=0:=by
  ext i J
  have h:=congrArg (fun A:Matrix (HistFace 2) Unit ℂ=>A J i) (actualDualDqZero432 (-p))
  simpa [Matrix.mul_apply,actualDualQCol432,actualDualQStarRow432,histD1star,histQstar,Matrix.transpose_apply,mul_comm] using h

theorem actualDualRankKG432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hG:∀i,S.Gmer p i≠0):
    actualHistRankOneK432 S p*actualHistGmerDiag432 S p=
      1-(actualHistoryMerRho432 S p)⁻¹ • (actualDualGqCol432 S p*actualDualQStarRow432 p):=by
  ext i j
  unfold actualHistGmerDiag432
  rw [Matrix.mul_diagonal,actualHistRankOneKG432 S p hG]
  simp [Matrix.one_apply,Matrix.mul_apply,actualDualGqCol432,actualDualQStarRow432,smul_eq_mul]
  ring

theorem actualDualRankGK432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hG:∀i,S.Gmer p i≠0)(hr:actualHistoryMerRho432 S p≠0):
    actualHistGmerDiag432 S p*actualHistRankOneK432 S p=
      1-(actualHistoryMerRho432 S p)⁻¹ • (actualDualQCol432 p*actualDualqGRow432 S p):=by
  ext i j
  unfold actualHistGmerDiag432
  rw [Matrix.diagonal_mul]
  by_cases h:i=j
  · subst j
    simp [actualHistRankOneK432,
      Matrix.one_apply,if_true,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,
      actualDualQCol432,actualDualqGRow432,smul_eq_mul]
    field_simp [hG i,hr] <;> ring
  · simp [actualHistRankOneK432,
      Matrix.one_apply,h,if_false,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,
      actualDualQCol432,actualDualqGRow432,smul_eq_mul]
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
