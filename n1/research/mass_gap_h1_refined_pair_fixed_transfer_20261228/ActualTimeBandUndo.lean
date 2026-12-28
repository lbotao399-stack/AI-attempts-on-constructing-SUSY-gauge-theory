import XuGap.PhysicalBand
import XuGap.ActualTransferKernelUndo
import XuGap.ActualTimeKernelL1
import XuGap.ActualTransferTimeReproduce
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (E:ℝ)
omit [CompleteSpace H] in
theorem actualTimeBand_cut_idem:S.cut E*S.cut E=S.cut E:=by
  ext v
  exact (S.cut_band E).idem v
omit [CompleteSpace H] in
theorem actualTimeBand_wave_add (x y:Momentum):
    S.bandWave E (x+y)=S.bandWave E x*S.bandWave E y:=by
  unfold JointSpectrum.bandWave
  rw [S.move_add]
  have hc:Commute (S.move y) (S.cut E):=S.U_cut _ _
  calc
    _ = S.move x*S.move y*(S.cut E*S.cut E):=by rw [actualTimeBand_cut_idem]
    _ = S.move x*(S.move y*S.cut E)*S.cut E:=by noncomm_ring
    _ = S.move x*(S.cut E*S.move y)*S.cut E:=
      congrArg (fun Z:H→L[ℂ] H=>S.move x*Z*S.cut E) hc.eq
    _ = _ :=by noncomm_ring
def actualTimeBand (u:Momentum) (t:ℝ):(H→L[ℂ] H)→L[ℂ](H→L[ℂ] H):=
  ContinuousLinearMap.mulLeftRight ℂ _ (S.bandWave E (t • u)) (S.bandWave E (-(t • u)))
omit [CompleteSpace H] in
theorem actualTimeBand_cont (he:0≤E) (u:Momentum):Continuous (actualTimeBand S E u):=
  ((ContinuousLinearMap.mulLeftRight ℂ (H→L[ℂ] H)).continuous.comp
    ((S.bandWave_cont he).comp (continuous_id.smul continuous_const))).clm_apply
      ((S.bandWave_cont he).comp (continuous_id.smul continuous_const).neg)
omit [CompleteSpace H] in
theorem actualTimeBand_add (u:Momentum) (t s:ℝ):
    actualTimeBand S E u (t+s)=actualTimeBand S E u t*actualTimeBand S E u s:=by
  ext B v
  change (S.bandWave E ((t+s) • u)*B*S.bandWave E (-((t+s) • u))) v=
    (S.bandWave E (t • u)*(S.bandWave E (s • u)*B*S.bandWave E (-(s • u)))*S.bandWave E (-(t • u))) v
  rw [add_smul,neg_add_rev,actualTimeBand_wave_add,actualTimeBand_wave_add]
  simp only [mul_assoc]
omit [CompleteSpace H] in
theorem actualTimeBand_contract (u:Momentum) (t:ℝ):‖actualTimeBand S E u t‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro B
  rw [one_mul]
  change ‖S.bandWave E (t • u)*B*S.bandWave E (-(t • u))‖≤_
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (S.bandWave_norm E _)).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (S.bandWave_norm E _))))
omit [CompleteSpace H] in
theorem actualTimeBand_matches (u:Momentum) (t:ℝ) (B:H→L[ℂ] H)
    (hB:compressed (S.cut E) B=B):
    actualTimeBand S E u t B=S.transport (t • u) B:=by
  change S.bandWave E (t • u)*B*S.bandWave E (-(t • u))=_
  rw [JointSpectrum.bandWave,JointSpectrum.bandWave,S.transport_apply]
  have hc:Commute (S.move (-(t • u))) (S.cut E):=S.U_cut _ _
  calc
    _ = S.move (t • u)*(S.cut E*B*S.cut E)*S.move (-(t • u)):=by
      rw [hc.eq];noncomm_ring
    _ = _ :=by rw [show S.cut E*B*S.cut E=compressed (S.cut E) B by rfl,hB]

omit [CompleteSpace H] in
theorem actualTimeBand_shell_compressed (he:0≤E) (r τ:ℝ)
    (Y:H→L[ℂ] H) (f:𝓢(Momentum,ℂ)):
    compressed (S.cut E) (shellRead f τ (S.moving Y E r))=shellRead f τ (S.moving Y E r):=by
  let A:=S.moving Y E r
  have hi:Integrable (fun x=>inverseKernel f x • A (shellShift τ x)):=
    (S.moving_regular Y he r).integrable (inverseKernel f) τ
  unfold compressed shellRead
  rw [←integral_const_mul_of_integrable hi,←integral_mul_const_of_integrable (hi.const_mul (S.cut E))]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_smul_comm,smul_mul_assoc]
  congr 1
  change S.cut E*(S.moving Y E r (shellShift τ x))*S.cut E=S.moving Y E r (shellShift τ x)
  have hh:S.moving Y E r (shellShift τ x)=
      S.cut E*(S.transport (r • shellShift τ x) Y)*S.cut E:=
    S.transport_cut (r • shellShift τ x) E Y
  rw [hh]
  calc
    _ = (S.cut E*S.cut E)*(S.transport (r • shellShift τ x) Y)*(S.cut E*S.cut E):=by noncomm_ring
    _ = _ :=by rw [actualTimeBand_cut_idem]

theorem actualTimeBand_transfer_remove {K:ℝ} (hK:0<K):
    ∃ b:ContDiffBump (0:ℝ),∀ (S:JointSpectrum H) (E:ℝ) (_he:0≤E) (u:Momentum)
      (Y:H→L[ℂ] H) (f:𝓢(Momentum,ℂ)) (τ:ℝ)
      (T:TransferBand E (S.moving Y E 1)),
      (∀ x B,T.shift x B=S.transport x B)→
      (∀ᶠ n in atTop,∀ i,i<T.waves.size n→T.waves.coeff n i≠0→f (τ⁻¹ • T.waves.freq n i)≠0→
        |⟪u,T.waves.freq n i⟫_ℝ|≤K)→
      ‖shellRead f τ (S.moving Y E 1)‖≤
        2*‖timeAverage b (actualTimeBand S E u) (shellRead f τ (S.moving Y E 1))‖:=by
  obtain ⟨b,hb⟩:=actualTimeKernel_fixed_bump (timeDilate timeLow K)
  refine ⟨b,fun S E he u Y f τ T hShift hSupport=>?_⟩
  let B:=shellRead f τ (S.moving Y E 1)
  have hB:compressed (S.cut E) B=B:=actualTimeBand_shell_compressed S E he 1 τ Y f
  have hRepro:=T.actual_time_reproduce (S.moving_regular Y he 1) f τ u hK hSupport
  have hRepro':B=∫ t:ℝ,timeDilate timeLow K t • actualTimeBand S E u t B:=by
    simpa only [actualTimeBand_matches S E u _ B hB,hShift] using hRepro
  exact actualTransferKernel_remove (actualTimeBand S E u) (actualTimeBand_cont S E he u)
    (actualTimeBand_add S E u) (actualTimeBand_contract S E u) _ B hRepro' b hb

#print axioms XuGap.actualTimeBand_cut_idem
#print axioms XuGap.actualTimeBand_wave_add
#print axioms XuGap.actualTimeBand_cont
#print axioms XuGap.actualTimeBand_add
#print axioms XuGap.actualTimeBand_contract
#print axioms XuGap.actualTimeBand_matches
#print axioms XuGap.actualTimeBand_shell_compressed
#print axioms XuGap.actualTimeBand_transfer_remove
end XuGap