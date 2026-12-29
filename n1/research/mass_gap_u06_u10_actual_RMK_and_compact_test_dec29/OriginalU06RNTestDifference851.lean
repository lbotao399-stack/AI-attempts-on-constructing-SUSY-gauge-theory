import XuGap.OriginalU06RNFullSupport851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped SchwartzMap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)

omit [CompleteSpace H] in
theorem originalU06ActualBlock_sub851 (f g:SpaceTest) (j k:ℕ):
    originalU06ActualBlock851 M (f-g) j k=
      originalU06ActualBlock851 M f j k-originalU06ActualBlock851 M g j k := by
  unfold originalU06ActualBlock851 originalU06CoarseBlock851
  simp only [SchwartzMap.sub_apply,sub_smul]
  rw [integral_sub (originalU06Coarse_integrable851 M f j k) (originalU06Coarse_integrable851 M g j k)]
  noncomm_ring

theorem originalU06RNColumn_sub851 (f g:SpaceTest) (j:ℕ):
    (originalU06RNFullRegister851 M (f-g)).cols j=
      (originalU06RNFullRegister851 M f).cols j-(originalU06RNFullRegister851 M g).cols j := by
  simp only [originalU06RNFullRegister_cols851,actualBlockColumn]
  simp_rw [originalU06ActualBlock_sub851 M f g]
  have hf:=actualBlockColumn_summable (originalU06ActualBlock851 M f)
    (originalU06Transfer_rows851 _ _ (originalU06ActualBlock_transfer851 M f)) j
  have hg:=actualBlockColumn_summable (originalU06ActualBlock851 M g)
    (originalU06Transfer_rows851 _ _ (originalU06ActualBlock_transfer851 M g)) j
  exact hf.tsum_sub hg

def originalU06ExplicitTestConstant851 (f:SpaceTest) (r:ℕ):ℝ :=
  9^r*weightIntegral (volume:Measure Momentum)*blockTest volume (axis 0) r f*(Real.exp 2*M.C)

omit [CompleteSpace H] in
theorem originalU06ExplicitTestConstant_nonneg851 (f:SpaceTest) (r:ℕ):
    0≤originalU06ExplicitTestConstant851 M f r := by
  unfold originalU06ExplicitTestConstant851
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (weightIntegral_nonneg _)) (apply_nonneg _ _))
    (mul_nonneg (Real.exp_nonneg _) M.nonneg)

theorem originalU06ActualBlock_explicit851 (f:SpaceTest) (r j k:ℕ):
    ‖originalU06ActualBlock851 M f j k‖≤
      originalU06ExplicitTestConstant851 M f r*(1+(j:ℝ)+k)^M.degree/(1+|(j:ℝ)-(k:ℝ)|)^r := by
  let C:=9^r*weightIntegral (volume:Measure Momentum)*blockTest volume (axis 0) r f
  have hC:0≤C:=by unfold C;exact mul_nonneg (mul_nonneg (by positivity)
    (weightIntegral_nonneg (volume:Measure Momentum))) (apply_nonneg _ _)
  have hcoarse:=actualWindowWave_schwartz S 1 zero_lt_one j k
    (originalU06SharpCut851 S M (max j k)) f r
  change (1+|(j:ℝ)-k|)^r*‖originalU06CoarseBlock851 M f j k‖≤_ at hcoarse
  have hcomp:‖originalU06ActualBlock851 M f j k‖≤‖originalU06CoarseBlock851 M f j k‖:=by
    unfold originalU06ActualBlock851
    exact (norm_mul_le _ _).trans ((mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (S.resolution.contract j)))
      (S.resolution.contract k) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
  rw [le_div_iff₀ (by positivity),mul_comm (‖originalU06ActualBlock851 M f j k‖)]
  refine (mul_le_mul_of_nonneg_left hcomp (by positivity)).trans (hcoarse.trans ?_)
  have hm:=originalU06SharpCut_bound851 S M (max j k)
  have hj:1+((max j k:ℕ):ℝ)≤1+(j:ℝ)+k:=by
    push_cast
    rcases le_total (j:ℝ) k with h | h
    · rw [max_eq_right h];linarith [Nat.cast_nonneg (α:=ℝ) j]
    · rw [max_eq_left h];linarith [Nat.cast_nonneg (α:=ℝ) k]
  exact (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hj _) (by have h:=M.nonneg;positivity))) hC).trans_eq (by
      unfold C originalU06ExplicitTestConstant851; ring)

theorem originalU06ActualRow_explicit851 (f:SpaceTest) (p j k:ℕ):
    (1+(j:ℝ))^p*‖originalU06ActualBlock851 M f j k‖≤
      originalU06ExplicitTestConstant851 M f (p+M.degree)*2^M.degree*(1+(k:ℝ))^(p+M.degree) := by
  let C:=originalU06ExplicitTestConstant851 M f (p+M.degree)
  let a:ℝ:=1+(k:ℝ)
  let b:ℝ:=1+|(j:ℝ)-(k:ℝ)|
  have hC:0≤C:=originalU06ExplicitTestConstant_nonneg851 M f _
  have hJ:1+(j:ℝ)≤a*b:=by
    unfold a b
    have h1:(j:ℝ)-(k:ℝ)≤|(j:ℝ)-(k:ℝ)|:=le_abs_self _
    nlinarith [Nat.cast_nonneg (α:=ℝ) k,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg ((j:ℝ)-(k:ℝ)))]
  have hJK:1+(j:ℝ)+k≤2*a*b:=by
    unfold a b at *
    have h1:(j:ℝ)-(k:ℝ)≤|(j:ℝ)-(k:ℝ)|:=le_abs_self _
    nlinarith [abs_nonneg ((j:ℝ)-(k:ℝ)),Nat.cast_nonneg (α:=ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg ((j:ℝ)-(k:ℝ)))]
  refine (mul_le_mul_of_nonneg_left (originalU06ActualBlock_explicit851 M f (p+M.degree) j k) (by positivity)).trans ?_
  change (1+(j:ℝ))^p*(C*(1+(j:ℝ)+k)^M.degree/b^(p+M.degree))≤_
  rw [←mul_div_assoc,div_le_iff₀ (by unfold b;positivity)]
  have hPowJ:=pow_le_pow_left₀ (by positivity) hJ p
  have hPowJK:=pow_le_pow_left₀ (by positivity) hJK M.degree
  calc
    _≤(a*b)^p*(C*(2*a*b)^M.degree):=
      mul_le_mul hPowJ (mul_le_mul_of_nonneg_left hPowJK hC) (by positivity) (by positivity)
    _=C*2^M.degree*(1+(k:ℝ))^(p+M.degree)*b^(p+M.degree):=by
      rw [pow_add,pow_add,mul_pow,mul_pow,mul_pow]
      unfold a; ring

theorem originalU06RNColumn_weightDiff851 (f g:SpaceTest) (p j k:ℕ):
    (1+(k:ℝ))^p*‖S.resolution.band k*((originalU06RNFullRegister851 M f).cols j-
          (originalU06RNFullRegister851 M g).cols j)‖≤
      originalU06ExplicitTestConstant851 M (f-g) (p+M.degree)*2^M.degree*(1+(j:ℝ))^(p+M.degree) := by
  rw [←originalU06RNColumn_sub851,originalU06RNFullRegister_cols851]
  have he:S.resolution.band k*actualBlockColumn (originalU06ActualBlock851 M (f-g)) j=
    originalU06ActualBlock851 M (f-g) k j := by
    ext v
    exact actualBlockColumn_slice S.resolution _ (originalU06ActualBlock_left851 M (f-g))
      (originalU06Transfer_rows851 _ _ (originalU06ActualBlock_transfer851 M (f-g))) k j v
  rw [he]
  exact originalU06ActualRow_explicit851 M (f-g) p k j

#print axioms originalU06ActualBlock_sub851
#print axioms originalU06RNColumn_sub851
#print axioms originalU06ActualBlock_explicit851
#print axioms originalU06ActualRow_explicit851
#print axioms originalU06RNColumn_weightDiff851
end
end XuGap.NativeSchwartz
