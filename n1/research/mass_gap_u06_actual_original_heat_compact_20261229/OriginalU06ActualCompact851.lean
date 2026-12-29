import XuGap.OriginalU06CompactMatrix851
import XuGap.ActualPointOriginRow

/-! Full spacetime Schwartz-smear of the actual original heat field,
using the exact already checked window Fourier decay theorem.
Coarse (j,j+2] window is only a bound; outer true unit band remains
exact in the physical compact source. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S) (f:SpaceTest)

omit [CompleteSpace H] in
theorem originalU06Window_unit851 (j:ℕ):
    actualEnergyWindow S 1 j*S.resolution.band j=S.resolution.band j:=by
  change S.read (actualEnergyWindowSymbol 1 j)*S.read (sliceSymbol j)=_
  rw [←S.mul (actualEnergyWindowSymbol_bounded _ _) (slice_bounded _)]
  have hs:(fun p=>actualEnergyWindowSymbol 1 j p*sliceSymbol j p)=sliceSymbol j:=by
    funext p
    unfold sliceSymbol
    split_ifs with hp
    · have hh:p.1≤(j:ℝ)+2:=by linarith [hp.2]
      simp [actualEnergyWindowSymbol,hh,hp.1]
    · simp
  rw [hs]
  rfl

omit [CompleteSpace H] in
theorem originalU06Wave_right851 (j:ℕ) (x:Momentum):
    actualWindowWave S 1 j x*S.resolution.band j=S.move x*S.resolution.band j:=by
  unfold actualWindowWave
  simp only [inv_one,one_smul,mul_assoc,originalU06Window_unit851]

omit [CompleteSpace H] in
theorem originalU06Wave_left851 (j:ℕ) (x:Momentum):
    S.resolution.band j*actualWindowWave S 1 j x=S.move x*S.resolution.band j:=by
  have h:(S.resolution.band j)*actualEnergyWindow S 1 j= S.resolution.band j:=by
    change S.read (sliceSymbol j)*S.read (actualEnergyWindowSymbol 1 j)=_
    rw [←S.mul (slice_bounded j) (actualEnergyWindowSymbol_bounded _ _)]
    rw [show (fun p=>sliceSymbol j p*actualEnergyWindowSymbol 1 j p)=
      (fun p=>actualEnergyWindowSymbol 1 j p*sliceSymbol j p) from funext fun _=>mul_comm _ _]
    rw [S.mul (actualEnergyWindowSymbol_bounded _ _) (slice_bounded j)]
    exact originalU06Window_unit851 j
  unfold actualWindowWave
  simp only [inv_one,one_smul]
  have hm:Commute (S.resolution.band j) (S.move x):=actualSpectralRead_commMove S (slice_bounded j) x
  rw [←mul_assoc,hm.eq,mul_assoc,h]

def originalU06CoarseIntegrand851 (j k:ℕ) (x:Momentum):H→L[ℂ]H:=
  actualWindowWave S 1 j x*originalU06SharpCut851 S M (max j k)*actualWindowWave S 1 k (-x)
def originalU06CoarseBlock851 (j k:ℕ):H→L[ℂ]H :=
  ∫ x:Momentum,f x • originalU06CoarseIntegrand851 M j k x
def originalU06ActualBlock851 (j k:ℕ):H→L[ℂ]H :=
  S.resolution.band j*originalU06CoarseBlock851 M f j k*S.resolution.band k

omit [CompleteSpace H] in
theorem originalU06Coarse_integrable851 (j k:ℕ):
    Integrable (fun x:Momentum=>f x • originalU06CoarseIntegrand851 M j k x):=by
  let A:=originalU06SharpCut851 S M (max j k)
  have hc:Continuous (originalU06CoarseIntegrand851 M j k):=
    ((actualWindowWave_cont S 1 zero_le_one j).mul continuous_const).mul
      ((actualWindowWave_cont S 1 zero_le_one k).comp continuous_neg)
  apply smear_integrable volume f hc (M:=‖A‖)
  intro x
  unfold originalU06CoarseIntegrand851
  exact (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (actualWindowWave_contract S 1 j x)))
    (actualWindowWave_contract S 1 k (-x)) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))

omit [CompleteSpace H] in
theorem originalU06ActualBlock_left851 (j k:ℕ):
    S.resolution.band j*originalU06ActualBlock851 M f j k=originalU06ActualBlock851 M f j k:=by
  unfold originalU06ActualBlock851
  simp only [←mul_assoc]
  have h:S.resolution.band j*S.resolution.band j=S.resolution.band j:=(S.slice_mul j j).trans (if_pos rfl)
  rw [h]

omit [CompleteSpace H] in
theorem originalU06ActualBlock_right851 (j k:ℕ):
    originalU06ActualBlock851 M f j k*S.resolution.band k=originalU06ActualBlock851 M f j k:=by
  unfold originalU06ActualBlock851
  have h:S.resolution.band k*S.resolution.band k=S.resolution.band k:=(S.slice_mul k k).trans (if_pos rfl)
  rw [mul_assoc,h]

theorem originalU06ActualBlock_transfer851:
    OriginalU06ActualTransfer851 (originalU06ActualBlock851 M f) M.degree:=by
  intro r
  let C:=9^r*weightIntegral (volume:Measure Momentum)*blockTest volume (axis 0) r f
  have hC:0≤C:=by unfold C;exact mul_nonneg (mul_nonneg (by positivity)
    (weightIntegral_nonneg (volume:Measure Momentum))) (apply_nonneg _ _)
  refine ⟨C*(Real.exp 2*M.C),by have h:=M.nonneg;positivity,fun j k=>?_⟩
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
    (pow_le_pow_left₀ (by positivity) hj _) (by have h:=M.nonneg;positivity))) hC).trans_eq (by ring)

#print axioms XuGap.NativeSchwartz.originalU06Window_unit851
#print axioms XuGap.NativeSchwartz.originalU06Coarse_integrable851
#print axioms XuGap.NativeSchwartz.originalU06ActualBlock_left851
#print axioms XuGap.NativeSchwartz.originalU06ActualBlock_right851
#print axioms XuGap.NativeSchwartz.originalU06ActualBlock_transfer851
end XuGap.NativeSchwartz
