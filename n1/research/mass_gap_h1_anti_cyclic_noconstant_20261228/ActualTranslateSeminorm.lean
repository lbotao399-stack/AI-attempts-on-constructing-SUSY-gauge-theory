import XuGap.ActualCroppedCenteredSum
import XuGap.CoreShift
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
omit [CompleteSpace H] in
theorem actualTranslate_piece_norm (x:Momentum) (j:ℕ) (v:S.resolution.smooth):
    ‖S.resolution.pieces.piece j (S.translate x v)‖=‖S.resolution.pieces.piece j v‖:=by
  change ‖S.read (sliceSymbol j) (S.move x v)‖=‖S.read (sliceSymbol j) v‖
  have h:=actualSpectralRead_commMove S (slice_bounded j) x
  rw [←ContinuousLinearMap.mul_apply,h.eq,ContinuousLinearMap.mul_apply]
  exact S.unitary _ _
omit [CompleteSpace H] in
theorem actualTranslate_p_le (x:Momentum) (m:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p m (S.translate x v)≤S.resolution.pieces.p m v:=by
  apply S.resolution.pieces.least
  intro j
  rw [actualTranslate_piece_norm]
  exact S.resolution.pieces.dom m j v
omit [CompleteSpace H] in
theorem actualTranslate_p_eq (x:Momentum) (m:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p m (S.translate x v)=S.resolution.pieces.p m v:=by
  refine le_antisymm (actualTranslate_p_le S x m v) ?_
  have h:S.translate (-x) (S.translate x v)=v:=Subtype.ext (by
    change S.move (-x) (S.move x v)=v
    rw [←ContinuousLinearMap.mul_apply,←S.move_add,neg_add_cancel,S.move_zero,ContinuousLinearMap.one_apply])
  simpa only [h] using actualTranslate_p_le S (-x) m (S.translate x v)
omit [CompleteSpace H] in
theorem actualTranslate_p_cont (m:ℕ) (v:S.resolution.smooth) (x:Momentum):
    Tendsto (fun y:Momentum=>S.resolution.pieces.p m (S.translate y v-S.translate x v)) (𝓝 x) (𝓝 0):=by
  let p:=S.resolution.pieces.p m
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp:0≤S.resolution.pieces.p (m+1) v:=apply_nonneg _ _
  obtain ⟨N,hN⟩:=exists_nat_gt (2*S.resolution.pieces.p (m+1) v/(ε/2))
  have hsmall (j:ℕ) (hj:N≤j) (y:Momentum):
      (1+(j:ℝ))^m * ‖S.resolution.pieces.piece j (S.translate y v-S.translate x v)‖≤ε/2:=by
    rw [map_sub]
    calc
      _ ≤ (1+(j:ℝ))^m*(‖S.resolution.pieces.piece j (S.translate y v)‖+
        ‖S.resolution.pieces.piece j (S.translate x v)‖):=mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ 2*S.resolution.pieces.p (m+1) v/(1+(j:ℝ)):=by
        rw [actualTranslate_piece_norm,actualTranslate_piece_norm,←two_mul,mul_left_comm,le_div_iff₀ (by positivity)]
        have h:=S.resolution.pieces.dom (m+1) j v
        rw [pow_succ] at h
        nlinarith
      _ ≤ _ :=by rw [div_le_iff₀ (by positivity)];rw [div_lt_iff₀ (by positivity)] at hN
                 have hnj:(N:ℝ)≤j:=by exact_mod_cast hj
                 nlinarith
  have hfinite:∀ᶠ y:Momentum in 𝓝 x, ∀ j∈Finset.range N,
      (1+(j:ℝ))^m * ‖S.resolution.pieces.piece j (S.translate y v-S.translate x v)‖≤ε/2:=by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hc:Continuous (fun y:Momentum=>(1+(j:ℝ))^m*‖S.read (sliceSymbol j) (S.move y v)-S.read (sliceSymbol j) (S.move x v)‖):=continuous_const.mul (((S.read (sliceSymbol j)).continuous.comp (S.move_strong v)).sub continuous_const).norm
    have h0:=hc.tendsto x
    simp only [sub_self,norm_zero,mul_zero] at h0
    filter_upwards [h0.eventually (eventually_le_nhds (half_pos hε))] with y hy
    simpa [UnitResolution.pieces,JointSpectrum.resolution,map_sub] using hy
  filter_upwards [hfinite] with y hy
  have hpy:p (S.translate y v-S.translate x v)≤ε/2:=by
    apply S.resolution.pieces.least
    intro j
    by_cases hj:j<N
    · exact hy j (Finset.mem_range.mpr hj)
    · exact hsmall j (Nat.le_of_not_gt hj) y
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (apply_nonneg _ _)]
  exact lt_of_le_of_lt hpy (by linarith)
#print axioms XuGap.actualTranslate_piece_norm
#print axioms XuGap.actualTranslate_p_le
#print axioms XuGap.actualTranslate_p_eq
#print axioms XuGap.actualTranslate_p_cont
end XuGap
