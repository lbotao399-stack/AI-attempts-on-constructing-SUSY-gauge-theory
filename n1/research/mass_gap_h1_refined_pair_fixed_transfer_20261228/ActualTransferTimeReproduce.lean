import XuGap.NestedShell
import XuGap.TimeShell
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
theorem actualTransferTime_phase (k u:Momentum) (t:ℝ):
    offsetPhase k (t • u)=timePhase ⟪u,k⟫_ℝ t:=by
  rw [offsetPhase,timePhase,real_inner_smul_left]
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
 {A : Momentum→Y} {E:ℝ} (T:TransferBand E A)
include T in
theorem TransferBand.actual_time_reproduce (a:RegularBand A) (f:𝓢(Momentum,ℂ))
    (τ:ℝ) (u:Momentum) {K:ℝ} (hK:0<K)
    (hSupport:∀ᶠ n in atTop,∀ i,i<T.waves.size n→T.waves.coeff n i≠0→f (τ⁻¹ • T.waves.freq n i)≠0→
      |⟪u,T.waves.freq n i⟫_ℝ|≤K):
    shellRead f τ A=∫ t:ℝ,timeDilate timeLow K t • T.shift (t • u) (shellRead f τ A):=by
  let g:=timeDilate timeLow K
  let φ:=fun t:ℝ=>fun k:Momentum=>timePhase ⟪u,k⟫_ℝ t * f (τ⁻¹ • k)
  have hi (k:Momentum):Integrable (fun t:ℝ=>g t*φ t k):=by
    simp_rw [φ,←mul_assoc]
    exact (phase_times g.integrable (timePhase_cont _) (timePhase_norm _)).mul_const _
  have hb (n:ℕ) (t:ℝ):‖T.waves.eval n (φ t)‖≤shellCost f*T.M:=by
    simpa only [φ,actualTransferTime_phase] using (T.modulated a f τ (t • u)).2 n
  have hl (t:ℝ):Tendsto (fun n=>T.waves.eval n (φ t)) atTop
    (𝓝 (T.shift (t • u) (shellRead f τ A))):=by
    simpa only [φ,actualTransferTime_phase] using (T.modulated a f τ (t • u)).1
  have htest:=T.waves.test g.integrable (fun k=>(timePhase_cont _).mul continuous_const) hi hb hl
  apply tendsto_nhds_unique (T.read f τ) (htest.congr' ?_)
  filter_upwards [hSupport] with n hn
  apply Finset.sum_congr rfl
  intro i hi'
  by_cases hc:T.waves.coeff n i=0
  · simp [hc]
  by_cases hf:f (τ⁻¹ • T.waves.freq n i)=0
  · simp [φ,hf]
  have ht:=hn i (Finset.mem_range.mp hi') hc hf
  have hφ:(∫ t:ℝ,g t*φ t (T.waves.freq n i))=f (τ⁻¹ • T.waves.freq n i):=by
    simp_rw [φ,←mul_assoc,integral_mul_const]
    change timeFreq g ⟪u,T.waves.freq n i⟫_ℝ * f (τ⁻¹ • T.waves.freq n i)=_
    rw [show timeFreq g ⟪u,T.waves.freq n i⟫_ℝ=1 by
      dsimp [g];rw [timeDilate_freq timeLow hK,timeLow_freq,timeCut_one (by rw [abs_div,abs_of_pos hK];exact (div_le_one hK).2 ht)];norm_num,one_mul]
  change (∫ t:ℝ,g t*φ t (T.waves.freq n i)) • T.waves.coeff n i=f (τ⁻¹ • T.waves.freq n i) • T.waves.coeff n i
  rw [hφ]

#print axioms XuGap.actualTransferTime_phase
#print axioms XuGap.TransferBand.actual_time_reproduce
end XuGap
