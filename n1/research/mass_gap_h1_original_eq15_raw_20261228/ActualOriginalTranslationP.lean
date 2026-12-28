import XuGap.Transport
import XuGap.ActualShiftCoreAlgebra
noncomputable section
open Filter Topology Metric
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S : JointSpectrum H)

theorem actualOriginalBand_move (j:ℕ) (x:Momentum) (v:H) :
    S.resolution.band j (S.move x v)=S.move x (S.resolution.band j v) := by
  change S.read (sliceSymbol j) (S.read (translationWave (splitPosition x)) v)=
    S.read (translationWave (splitPosition x)) (S.read (sliceSymbol j) v)
  rw [←ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply,
    ←S.mul (slice_bounded _) (translationWave_bounded _),←S.mul (translationWave_bounded _) (slice_bounded _)]
  exact congrArg (fun f=>S.read f v) (funext fun _=>mul_comm _ _)

theorem actualOriginalTranslation_p (m:ℕ) (x:Momentum) (v:S.resolution.smooth) :
    S.resolution.pieces.p m (S.translate x v)=S.resolution.pieces.p m v := by
  have he (j:ℕ) : S.resolution.pieces.weight m j (S.translate x v)=
      S.resolution.pieces.weight m j v := by
    rw [EnergyPieces.weight_apply,EnergyPieces.weight_apply]
    change (1+(j:ℝ))^m*‖S.resolution.band j (S.move x v)‖=_
    rw [actualOriginalBand_move,JointSpectrum.move,S.unitary]
    rfl
  rw [EnergyPieces.p,Seminorm.iSup_apply (S.resolution.pieces.bdd m),Seminorm.iSup_apply (S.resolution.pieces.bdd m)]
  simp_rw [he]

theorem actualOriginalTranslation_p_cont (m:ℕ) (v:S.resolution.smooth) (x₀:Momentum) :
    Tendsto (fun x:Momentum=>S.resolution.pieces.p m (S.translate x v-S.translate x₀ v)) (𝓝 x₀) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let P := S.resolution.pieces.p (m+1) v
  have hP : 0≤P := apply_nonneg _ _
  obtain ⟨N,hN⟩ := exists_nat_ge (4*P/ε)
  have hlarge (j:ℕ) (hj:N≤j) (x:Momentum) :
      (1+(j:ℝ))^m*‖S.resolution.pieces.piece j (S.translate x v-S.translate x₀ v)‖≤ε/2 := by
    change (1+(j:ℝ))^m*‖S.resolution.band j (S.move x v-S.move x₀ v)‖≤_
    rw [map_sub,actualOriginalBand_move,actualOriginalBand_move]
    have h := (norm_sub_le (S.move x (S.resolution.band j v)) (S.move x₀ (S.resolution.band j v)))
    unfold JointSpectrum.move at h
    rw [S.unitary,S.unitary] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    have hdom := S.resolution.pieces.dom (m+1) j v
    change (1+(j:ℝ))^(m+1)*‖S.resolution.band j v‖≤P at hdom
    have hh : 4*P≤ε*(1+(j:ℝ)) := by
      have hj' : (N:ℝ)≤j := by exact_mod_cast hj
      have hN' := (div_le_iff₀ hε).1 hN
      nlinarith only [hN',hj',hε,mul_le_mul_of_nonneg_left (show (N:ℝ)≤1+(j:ℝ) by linarith) hε.le]
    have he : (1+(j:ℝ))^m*(‖S.resolution.band j v‖+‖S.resolution.band j v‖)*(1+(j:ℝ))≤(ε/2)*(1+(j:ℝ)) := by
      rw [show (1+(j:ℝ))^m*(‖S.resolution.band j v‖+‖S.resolution.band j v‖)*(1+(j:ℝ))=
        2*((1+(j:ℝ))^(m+1)*‖S.resolution.band j v‖) by rw [pow_succ];ring]
      linarith
    exact le_of_mul_le_mul_right he (by positivity)
  have hsmall (j:ℕ) : ∀ᶠ x in 𝓝 x₀,
      (1+(j:ℝ))^m*‖S.resolution.pieces.piece j (S.translate x v-S.translate x₀ v)‖≤ε/2 := by
    have hc : Continuous (fun x:Momentum=>(1+(j:ℝ))^m*
      ‖S.resolution.band j (S.move x v-S.move x₀ v)‖) :=
      continuous_const.mul (((S.resolution.band j).continuous.comp ((S.move_strong v).sub continuous_const)).norm)
    have hz : (1+(j:ℝ))^m*‖S.resolution.band j (S.move x₀ v-S.move x₀ v)‖<ε/2 := by simp [hε]
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with x hx
    exact hx.le
  filter_upwards [(Finset.eventually_all (Finset.range N)).2 (fun j _=>hsmall j)] with x hx
  have hb : S.resolution.pieces.p m (S.translate x v-S.translate x₀ v)≤ε/2 := by
    apply S.resolution.pieces.least
    intro j
    by_cases hj : j<N
    · exact hx j (Finset.mem_range.mpr hj)
    · exact hlarge j (Nat.le_of_not_gt hj) x
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (apply_nonneg _ _)]
  linarith

#print axioms XuGap.actualOriginalBand_move
#print axioms XuGap.actualOriginalTranslation_p
#print axioms XuGap.actualOriginalTranslation_p_cont
end XuGap