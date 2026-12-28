import XuGap.ActualWindowWave
import XuGap.ContinuumDomain
import XuGap.RealCutoff
noncomputable section
open Set MeasureTheory Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : JointSpectrum H)
omit [CompleteSpace H] in
theorem actualEnergyWindow_inside (e E : ℝ) (he : 0≤e) (j:ℕ) (hE:e*(j+2)≤E) :
    S.cut E*actualEnergyWindow S e j=actualEnergyWindow S e j := by
  rw [actualEnergyWindow_eq S e he j]
  by_cases hj:j=0
  · rw [if_pos hj,sub_zero,S.larger _ _ hE]
  · rw [if_neg hj,mul_sub,S.larger _ _ hE,S.larger _ _ (le_trans
      (mul_le_mul_of_nonneg_left (by linarith : (j:ℝ)≤(j:ℝ)+2) he) hE)]

omit [CompleteSpace H] in
theorem actualEnergyWindow_inside_right (e E : ℝ) (he : 0≤e) (j:ℕ) (hE:e*(j+2)≤E) :
    actualEnergyWindow S e j*S.cut E=actualEnergyWindow S e j := by
  change S.read (actualEnergyWindowSymbol e j)*S.cut E=actualEnergyWindow S e j
  rw [(S.cut_comm (actualEnergyWindowSymbol_bounded e j) E).eq]
  exact actualEnergyWindow_inside S e E he j hE

theorem actualWindowWave_schwartz (e : ℝ) (he:0<e) (j k:ℕ)
    (D:H→L[ℂ] H) (f:SpaceTest) (N:ℕ) :
    (1+|(j:ℝ)-k|)^N*‖∫ x,f x • (actualWindowWave S e j x*D*actualWindowWave S e k (-x))‖≤
      9^N*weightIntegral (volume:Measure Momentum)*blockTest volume (axis 0) N f*‖D‖ := by
  let A:=S.read (actualWindowEnergyCap e j)
  let B:=S.read (actualWindowEnergyCap e k)
  let R:=A-(j:ℂ) • (1:H→L[ℂ] H)
  let T:=B-(k:ℂ) • (1:H→L[ℂ] H)
  let Y (x:Momentum):=actualWindowWave S e j x*D*actualWindowWave S e k (-x)
  have hR : ‖R‖≤2:=actualWindowEnergyCap_cost S e j
  have hT : ‖T‖≤2:=actualWindowEnergyCap_cost S e k
  apply actualWindow_schwartz_row R T ((j:ℝ)-k) hR hT f (axis 0) Y
  · exact ((actualWindowWave_cont S e he.le j).mul continuous_const).mul
      ((actualWindowWave_cont S e he.le k).comp continuous_neg)
  · intro x
    exact (norm_mul_le _ _).trans (by
      have ha:=actualWindowWave_contract S e j x
      have hb:=actualWindowWave_contract S e k (-x)
      exact mul_le_mul ( (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha))
        hb (norm_nonneg _) (norm_nonneg _) |>.trans (by simp))
  · intro x
    have h := ((actualWindowWave_direction S e he j x).mul_const D).mul
      (actualWindowWave_direction_negative S e he k x)
    unfold HasLineDerivAt
    change HasDerivAt (fun t:ℝ=>actualWindowWave S e j (x+t • axis 0)*D*actualWindowWave S e k (-(x+t • axis 0))) _ 0
    simp only [zero_smul,add_zero] at h
    have hEq : timeAction 1 (((((j:ℝ)-k):ℝ):ℂ) • 1+R) T (Y x) =
        Complex.I • (A*Y x-Y x*B) := by
      change (Complex.I * (↑(1:ℝ):ℂ)) •
        ((((((j:ℝ)-k):ℝ):ℂ) • (1:H→L[ℂ] H)+R)*(Y x) - (Y x)*T) =
        Complex.I • (A*Y x-Y x*B)
      congr 1
      · simp
      unfold R T
      push_cast
      simp only [sub_smul,add_mul,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
      abel
    rw [hEq]
    convert h using 1
    unfold A B Y
    simp only [smul_mul_assoc,mul_smul_comm,mul_assoc,smul_sub,neg_smul]
    abel_nf
    simp only [mul_smul_comm,smul_mul_assoc,mul_assoc]

#print axioms XuGap.actualEnergyWindow_inside
#print axioms XuGap.actualEnergyWindow_inside_right
#print axioms XuGap.actualWindowWave_schwartz
end XuGap
