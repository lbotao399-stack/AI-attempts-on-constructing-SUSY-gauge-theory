import XuGap.ActualPointOriginRow
import XuGap.ActualWindowWave
noncomputable section
open Set MeasureTheory Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
theorem actualWindow_time_schwartz_row (R S : H →L[ℂ] H) (d : ℝ)
    (hR : ‖R‖≤2) (hS : ‖S‖≤2)
    (f : 𝓢(ℝ,ℂ)) (v : ℝ)
    (U : ℝ→H →L[ℂ] H) {M : ℝ}
    (hu : Continuous U) (hm : ∀ x, ‖U x‖≤M)
    (hd : ∀ x, HasLineDerivAt ℝ U (timeAction 1 ((d:ℂ) • 1+R) S (U x)) x v)
    (N : ℕ) :
    (1+|d|)^N*‖∫ x, f x • U x‖ ≤
      9^N*weightIntegral (volume : Measure ℝ)*blockTest volume v N f*M := by
  let g := ((SchwartzMap.pderivCLM ℂ v)^N) f
  have hM : 0≤M := (norm_nonneg (U 0)).trans (hm 0)
  have hw := weightIntegral_nonneg (volume : Measure ℝ)
  have htest0 : smearTest volume f ≤ blockTest volume v N f := by
    change smearTest volume f≤smearTest volume f+smearTest volume g
    exact le_add_of_nonneg_right (apply_nonneg _ _)
  have htest1 : smearTest volume g ≤ blockTest volume v N f := by
    change smearTest volume g≤smearTest volume f+smearTest volume g
    exact le_add_of_nonneg_left (apply_nonneg _ _)
  rcases le_total |d| 8 with hh | hh
  · have h1 : (1+|d|)^N≤(9:ℝ)^N := pow_le_pow_left₀ (by positivity) (by linarith) _
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    calc
      _ ≤ 9^N*((∫ x, ‖f x‖)*M) := mul_le_mul_of_nonneg_left
        (convolution_L1 volume f f.integrable hm) (by positivity)
      _ ≤ 9^N*(weightIntegral volume*blockTest volume v N f*M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((schwartz_L1 volume f).trans
            (mul_le_mul_of_nonneg_left htest0 hw)) hM) (by positivity)
      _ = _ := by ring
  · have h1 : (1+|d|)^N≤(9*(|d|-4))^N := pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [mul_pow] at h1
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    calc
      _ ≤ 9^N*((∫ x, ‖g x‖)*M) := mul_le_mul_of_nonneg_left
        (schwartz_transfer volume f _ (by linarith : 0≤|d|-4)
          (actualWindow_timeAction_lower R S d hR hS) hu hm hd N) (by positivity)
      _ ≤ 9^N*(weightIntegral volume*blockTest volume v N f*M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((schwartz_L1 volume g).trans
            (mul_le_mul_of_nonneg_left htest1 hw)) hM) (by positivity)
      _ = _ := by ring

theorem actualWindowTime_schwartz (e:ℝ) (he:0<e) (j k:ℕ) (D:H→L[ℂ] H) (f:TimeTest) (N:ℕ):
    (1+|(j:ℝ)-k|)^N*‖∫ t:ℝ,f t • (actualWindowWave S e j (t • axis 0)*D*
      actualWindowWave S e k (-(t • axis 0)))‖≤
      9^N*weightIntegral (volume:Measure ℝ)*blockTest volume (1:ℝ) N f*‖D‖ := by
  let A:=S.read (actualWindowEnergyCap e j)
  let B:=S.read (actualWindowEnergyCap e k)
  let R:=A-(j:ℂ) • (1:H→L[ℂ] H)
  let T:=B-(k:ℂ) • (1:H→L[ℂ] H)
  let Y (t:ℝ):=actualWindowWave S e j (t • axis 0)*D*actualWindowWave S e k (-(t • axis 0))
  have hR : ‖R‖≤2:=actualWindowEnergyCap_cost S e j
  have hT : ‖T‖≤2:=actualWindowEnergyCap_cost S e k
  apply actualWindow_time_schwartz_row R T ((j:ℝ)-k) hR hT f (1:ℝ) Y
  · have hc:Continuous (fun t:ℝ=>t • axis 0):=continuous_id.smul continuous_const
    exact (((actualWindowWave_cont S e he.le j).comp hc).mul continuous_const).mul
      ((actualWindowWave_cont S e he.le k).comp hc.neg)
  · intro t
    exact (norm_mul_le _ _).trans (by
      have ha:=actualWindowWave_contract S e j (t • axis 0)
      have hb:=actualWindowWave_contract S e k (-(t • axis 0))
      exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha))
        hb (norm_nonneg _) (norm_nonneg _) |>.trans (by simp))
  · intro x
    have h := ((actualWindowWave_direction S e he j (x • axis 0)).mul_const D).mul
      (actualWindowWave_direction_negative S e he k (x • axis 0))
    unfold HasLineDerivAt
    change HasDerivAt (fun t:ℝ=>actualWindowWave S e j ((x+t*1) • axis 0)*D*
      actualWindowWave S e k (-((x+t*1) • axis 0))) _ 0
    simp only [mul_one,zero_smul,add_zero] at h ⊢
    simp only [add_smul]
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
#print axioms XuGap.actualWindow_time_schwartz_row
#print axioms XuGap.actualWindowTime_schwartz
end XuGap
