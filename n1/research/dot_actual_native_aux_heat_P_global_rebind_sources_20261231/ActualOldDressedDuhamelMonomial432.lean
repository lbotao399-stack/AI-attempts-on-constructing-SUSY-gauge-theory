import ActualOldCumulativeDressedDuhamelWords432

/-! Actual fixed selected same-time Duhamel ad monomials.
This is the literal numerical polynomial source behind the
ordered simplex suffix-denominator formula. No analytic
or derivative continuation across repair branches. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators Matrix
noncomputable section
variable {F:Type}[Fintype F][DecidableEq F][LinearOrder F]
variable {A A1 A0:PathMatrix F F}

theorem actualOldRotationAdMonomial432
    (J:Matrix F F ℂ)(out input:SignedSlot F)
    (p:ActualOldSameBareAdExpPath432 A)(t:ℝ):
    actualOldSameBareAdExpCoeff432 J out input p t=
      (t:ℂ)^p.degree*actualOldSameBareAdExpCoeff432 J out input p 1:=by
  unfold actualOldSameBareAdExpCoeff432
  split <;> simp_all <;> ring

theorem actualOldNumberAdMonomial432
    (out input:SignedSlot F)(p:ActualOldNumberAdExpPath432 A)(t:ℝ):
    actualOldNumberAdExpCoeff432 out input p t=
      (t:ℂ)^p.degree*actualOldNumberAdExpCoeff432 out input p 1:=by
  unfold actualOldNumberAdExpCoeff432
  split <;> simp_all <;> ring

theorem actualOldRotationDuhamelMonomial432
    (shape:∀i j,A1.Path i j≃A0.Path i j)(J:Matrix F F ℂ)
    (p:ActualOldSameBareDuhamelPath432 A1)(t:ℝ):
    actualOldSameBareDuhamelCoeff432 A1 A0 shape J p t=
      (t:ℂ)^(p.adL.degree+p.adR.degree)*
        actualOldSameBareDuhamelCoeff432 A1 A0 shape J p 1:=by
  unfold actualOldSameBareDuhamelCoeff432
  dsimp
  rw [actualOldRotationAdMonomial432 J _ _ p.adL t,
    actualOldRotationAdMonomial432 J _ _ p.adR t,pow_add]
  ring

theorem actualOldNumberDuhamelMonomial432
    (shape:∀i j,A1.Path i j≃A0.Path i j)
    (p:ActualOldNumberDuhamelPath432 A1)(t:ℝ):
    actualOldNumberDuhamelCoeff432 shape p t=
      (t:ℂ)^(p.adL.degree+p.adR.degree)*actualOldNumberDuhamelCoeff432 shape p 1:=by
  unfold actualOldNumberDuhamelCoeff432
  dsimp
  rw [actualOldNumberAdMonomial432 _ _ p.adL t,
    actualOldNumberAdMonomial432 _ _ p.adR t,pow_add]
  ring

/-- The actual ordered suffix denominator is defined on the
individual chosen ad-pair degrees; never merge raw words. -/
def actualOldDuhamelDegreeDenominator432:List ℕ→ℕ
  | []=>1
  | k::ks=>(k+ks.sum+ks.length+1)*actualOldDuhamelDegreeDenominator432 ks

theorem actualOldDuhamelDegreeDenominator_factorial432 (ks:List ℕ):
    ks.length.factorial≤actualOldDuhamelDegreeDenominator432 ks:=by
  induction ks with
  | nil=>simp [actualOldDuhamelDegreeDenominator432]
  | cons k ks ih=>
    simp only [List.length_cons,Nat.factorial_succ,actualOldDuhamelDegreeDenominator432]
    exact Nat.mul_le_mul (by omega) ih

def actualOldRotationDuhamelDegree432
    (p:ActualOldSameBareDuhamelPath432 A):ℕ:=p.adL.degree+p.adR.degree

def actualOldNumberDuhamelDegree432
    (p:ActualOldNumberDuhamelPath432 A):ℕ:=p.adL.degree+p.adR.degree

end
end Step17Source.Occupied.Marked
