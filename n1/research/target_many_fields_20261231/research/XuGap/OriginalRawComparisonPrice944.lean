import XuGap.OriginalRawComparisonGroup944

/-! Original Rotation §4 / Regions(3) absolute price of RAW comparison
mode reduction including the exact ordinary half-unit contact. Site,
spin, color and raw occurrence supports are kept by the caller. -/
namespace XuGap.MagneticFock947
open scoped BigOperators
noncomputable section
open RawComparisonNormal944

def originalRawNormalDegree944 :RawComparisonNormal944→ℕ
 | zero=>0 | unit=>0 | creation=>1 | erasure=>1 | createErase=>2 | eraseCreate=>2

def originalRawNormalPrice944 (v:ℝ):RawComparisonNormal944→ℝ
 | zero=>0 | unit=>1 | creation=>v | erasure=>v | createErase=>v^2+1/2 | eraseCreate=>v^2+1/2

theorem originalRawNormalStepDegree944 (b:Bool) (k:RawComparisonNormal944):
    originalRawNormalDegree944 (originalRawNormalStep944 b k)≤originalRawNormalDegree944 k+1:=by
  cases b <;> cases k <;> decide

theorem originalRawNormalWordDegree944 (l:List Bool):
    originalRawNormalDegree944 (originalRawOneModeNormal944 l)≤l.length:=by
  induction l with
  | nil=>decide
  | cons b l ih=>
    simp only [originalRawOneModeNormal944,List.length_cons]
    exact le_trans (originalRawNormalStepDegree944 b _) (Nat.add_le_add_right ih 1)

theorem originalRawNormalPriceDegree944 (v:ℝ) (hv:0≤v) (k:RawComparisonNormal944):
    originalRawNormalPrice944 v k≤(1+v)^(originalRawNormalDegree944 k):=by
  cases k <;> simp [originalRawNormalPrice944,originalRawNormalDegree944] <;> nlinarith

theorem originalRawNormalWordPrice944 (v:ℝ) (hv:0≤v) (l:List Bool):
    originalRawNormalPrice944 v (originalRawOneModeNormal944 l)≤(1+v)^l.length:=by
  apply le_trans (originalRawNormalPriceDegree944 v hv _)
  exact pow_le_pow_right₀ (by linarith) (originalRawNormalWordDegree944 l)

variable {n:ℕ}
def originalRawModeLetters944 (l:List (RawComparisonSlot944 n)) (i:Fin n):List Bool:=
  (l.filter (fun z=>z.1==i)).map Prod.snd

theorem originalRawModeLengthPartition944 (l:List (RawComparisonSlot944 n)):
    ∑ i:Fin n,(originalRawModeLetters944 l i).length=l.length:=by
  classical
  induction l with
  | nil=>simp [originalRawModeLetters944]
  | cons z l ih=>
    have h:∀ i:Fin n,(originalRawModeLetters944 (z::l) i).length=
      (originalRawModeLetters944 l i).length+(if i=z.1 then 1 else 0):=by
      intro i
      by_cases hi:i=z.1
      · simp [originalRawModeLetters944,hi]
      · simp [originalRawModeLetters944,hi,Ne.symm hi]
    simp_rw [h,Finset.sum_add_distrib,ih]
    simp

theorem originalRawTotalModePrice944 (v:ℝ) (hv:0≤v) (l:List (RawComparisonSlot944 n)):
    (∏ i:Fin n,originalRawNormalPrice944 v (originalRawOneModeNormal944 (originalRawModeLetters944 l i)))≤
      (1+v)^l.length:=by
  calc
    _≤∏ i:Fin n,(1+v)^(originalRawModeLetters944 l i).length:=by
      apply Finset.prod_le_prod
      · intro i hi; cases originalRawOneModeNormal944 (originalRawModeLetters944 l i) <;>
          simp [originalRawNormalPrice944,hv] <;> positivity
      · intro i hi; exact originalRawNormalWordPrice944 v hv _
    _=(1+v)^l.length:=by rw [Finset.prod_pow_eq_pow_sum,originalRawModeLengthPartition944]

/-- The optional deletion/representative overcount is an independent
constant per original raw letter, never factorial in its number. -/
theorem originalRawTotalComparisonPrice944 (v:ℝ) (hv:0≤v) (l:List (RawComparisonSlot944 n)):
    (2:ℝ)^l.length *
      (∏ i:Fin n,originalRawNormalPrice944 v (originalRawOneModeNormal944 (originalRawModeLetters944 l i)))≤
      (2*(1+v))^l.length:=by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (originalRawTotalModePrice944 v hv l) (by positivity)

#print axioms originalRawNormalStepDegree944
#print axioms originalRawNormalWordDegree944
#print axioms originalRawNormalPriceDegree944
#print axioms originalRawNormalWordPrice944
#print axioms originalRawModeLengthPartition944
#print axioms originalRawTotalModePrice944
#print axioms originalRawTotalComparisonPrice944
end
end XuGap.MagneticFock947
