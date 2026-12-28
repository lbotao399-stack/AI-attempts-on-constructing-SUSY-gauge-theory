import XuGap.ActualPointCutWindowBound
import XuGap.ActualOriginalRowSummation
noncomputable section
open MeasureTheory Topology Filter
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
namespace ActualUltraPreHilbert
variable (e:ℕ→ℝ) (he:∀ n,0<e n) (a:ℕ→ℂ) (i:ι) (f:SpaceTest)
def actualGlobalPointBlock (l m n:ℕ) : H→L[ℂ] H :=
  actualPointCutIntegral X i (e n)⁻¹ (e n*l) (e n*m) (e n*(2+(l:ℝ)+m)) (a n) f
include he in
theorem actualGlobalPointBlock_leftNest {l k:ℕ} (hl:l≤k) (m n:ℕ) :
    S.cut (e n*l)*actualGlobalPointBlock X e a i f k m n =
    actualGlobalPointBlock X e a i f l m n := by
  unfold actualGlobalPointBlock
  have h₀:0≤e n*(2+(k:ℝ)+m):=mul_nonneg (he n).le (by positivity)
  rw [actualPointCutIntegral_left X i _ _ _ _ _ h₀ (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (he n).le)]
  apply actualPointCutIntegral_change X i
  all_goals apply mul_le_mul_of_nonneg_left _ (he n).le
  · linarith [Nat.cast_nonneg (α:=ℝ) m]
  · linarith [Nat.cast_nonneg (α:=ℝ) l]
  · linarith [(show (l:ℝ)≤k by exact_mod_cast hl)]
include he in
theorem actualGlobalPointBlock_rightNest (l:ℕ) {m k:ℕ} (hm:m≤k) (n:ℕ) :
    actualGlobalPointBlock X e a i f l k n*S.cut (e n*m)=actualGlobalPointBlock X e a i f l m n := by
  unfold actualGlobalPointBlock
  have h₀:0≤e n*(2+(l:ℝ)+k):=mul_nonneg (he n).le (by positivity)
  rw [actualPointCutIntegral_right X i _ _ _ _ _ h₀ (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (he n).le)]
  apply actualPointCutIntegral_change X i
  all_goals apply mul_le_mul_of_nonneg_left _ (he n).le
  · linarith [Nat.cast_nonneg (α:=ℝ) m]
  · linarith [Nat.cast_nonneg (α:=ℝ) l]
  · linarith [(show (m:ℝ)≤k by exact_mod_cast hm)]

variable (d:ℕ) {C:ℝ} (hC:0≤C)
variable (h:∀ n j k:ℕ,‖a n • physicalPoint (X.fields.form i) (e n*(2+(j:ℝ)+k)) 0‖≤C*(1+(j:ℝ)+k)^d)
include he hC h in
theorem actualGlobalPointBlock_evenRow (N l m n j k:ℕ) (hj:2*(j+1)≤l) (hk:2*(k+1)≤m) :
    ‖actualEvenWindow S (e n) j*actualGlobalPointBlock X e a i f l m n*actualEvenWindow S (e n) k‖≤
      (9^N*weightIntegral (volume:Measure Momentum)*blockTest volume (axis 0) N f*C)*
        (1+((2*j:ℕ):ℝ)+((2*k:ℕ):ℝ))^d/(1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|)^N := by
  unfold actualGlobalPointBlock actualEvenWindow
  apply actualPointCutWindow_bound X i (e n) (e n*l) (e n*m) _ (he n) (mul_nonneg (he n).le (by positivity))
  · apply mul_le_mul_of_nonneg_left _ (he n).le
    exact_mod_cast (show 2*j+2≤l by omega)
  · apply mul_le_mul_of_nonneg_left _ (he n).le
    exact_mod_cast (show 2*k+2≤m by omega)
  · apply mul_le_mul_of_nonneg_left _ (he n).le
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  · apply mul_le_mul_of_nonneg_left _ (he n).le
    linarith [Nat.cast_nonneg (α:=ℝ) l]
  · exact hC
  · exact h n (2*j) (2*k)

include h in
theorem actualGlobalPointBlock_size (l m:ℕ) :
    ∃ K:ℝ,∀ n,‖actualGlobalPointBlock X e a i f l m n‖≤K := by
  refine ⟨(∫ x,‖f x‖)*C*(1+(l:ℝ)+m)^d, fun n=>?_⟩
  unfold actualGlobalPointBlock
  exact (actualPointCutIntegral_bound X i _ _ _ _ _ f).trans
    ((mul_le_mul_of_nonneg_left (h n l m) (integral_nonneg fun _=>norm_nonneg _)).trans_eq (by ring))

#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointBlock_leftNest
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointBlock_rightNest
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointBlock_evenRow
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointBlock_size
end ActualUltraPreHilbert
end XuGap
