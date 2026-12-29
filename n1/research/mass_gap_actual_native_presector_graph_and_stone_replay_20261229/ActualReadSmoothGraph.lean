import XuGap.SpectralBands
import XuGap.FourGenerators
noncomputable section
open Filter Topology
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S:JointSpectrum H)
omit [CompleteSpace H] in
theorem actualReadSmooth_commute {f g:FourMomentum→ℂ} (hf:BoundedSymbol f) (hg:BoundedSymbol g):
    S.read f*S.read g=S.read g*S.read f:=by
  rw [←S.mul hf hg,←S.mul hg hf]
  exact congrArg S.read (funext fun _=>mul_comm _ _)
omit [CompleteSpace H] in
theorem actualReadSmooth_mem (f:FourMomentum→ℂ) (hf:BoundedSymbol f)
    (v:S.resolution.smooth):S.read f v∈S.resolution.smooth:=by
  intro m
  refine ⟨‖S.read f‖*S.resolution.pieces.p m v,fun j=>?_⟩
  change (1+(j:ℝ))^m*‖S.read (sliceSymbol j) (S.read f v)‖≤_
  rw [←ContinuousLinearMap.mul_apply,actualReadSmooth_commute S (slice_bounded j) hf,ContinuousLinearMap.mul_apply]
  refine (mul_le_mul_of_nonneg_left ((S.read f).le_opNorm _) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (S.resolution.pieces.dom m j v) (norm_nonneg _)
def actualReadSmooth (f:FourMomentum→ℂ) (hf:BoundedSymbol f):
    Module.End ℂ S.resolution.smooth:=
  ((S.read f).toLinearMap.comp S.resolution.smooth.subtype).codRestrict _
    (actualReadSmooth_mem S f hf)
omit [CompleteSpace H] in
theorem actualReadSmooth_p_bound (f:FourMomentum→ℂ) (hf:BoundedSymbol f)
    (v:S.resolution.smooth) (m:ℕ):
    S.resolution.pieces.p m (actualReadSmooth S f hf v)≤‖S.read f‖*S.resolution.pieces.p m v:=by
  apply S.resolution.pieces.least
  intro j
  change (1+(j:ℝ))^m*‖S.read (sliceSymbol j) (S.read f v)‖≤_
  rw [←ContinuousLinearMap.mul_apply,actualReadSmooth_commute S (slice_bounded j) hf,ContinuousLinearMap.mul_apply]
  refine (mul_le_mul_of_nonneg_left ((S.read f).le_opNorm _) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (S.resolution.pieces.dom m j v) (norm_nonneg _)
omit [CompleteSpace H] in
theorem actualReadSmooth_sub (f g:FourMomentum→ℂ) (hf:BoundedSymbol f) (hg:BoundedSymbol g)
    (v:S.resolution.smooth):
    actualReadSmooth S f hf v-actualReadSmooth S g hg v=
      actualReadSmooth S (fun p=>f p-g p) (hf.diff hg) v:=by
  apply Subtype.ext
  change S.read f v-S.read g v=S.read (fun p=>f p-g p) v
  rw [S.sub hf hg,ContinuousLinearMap.sub_apply]
omit [CompleteSpace H] in
theorem actualReadSmooth_graph_tendsto
    (f:ℕ→FourMomentum→ℂ) (g:FourMomentum→ℂ)
    (hf:∀ n,BoundedSymbol (f n)) (hg:BoundedSymbol g)
    {K:ℝ} (hK:0≤K) (hBound:∀ n p,‖f n p-g p‖≤K)
    (hLim:∀ p,Tendsto (fun n=>f n p) atTop (𝓝 (g p)))
    (v:S.resolution.smooth) (m:ℕ):
    Tendsto (fun n=>S.resolution.pieces.p m (actualReadSmooth S (f n) (hf n) v-
      actualReadSmooth S g hg v)) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_gt (K*S.resolution.pieces.p (m+1) v/(ε/2))
  have hsmall (j:ℕ) (hj:N≤j) (n:ℕ):
      (1+(j:ℝ))^m*‖S.resolution.pieces.piece j (actualReadSmooth S (f n) (hf n) v-
        actualReadSmooth S g hg v)‖≤ε/2:=by
    rw [actualReadSmooth_sub]
    let d:=fun p=>f n p-g p
    have hb:‖S.read d‖≤K:=S.cost ((hf n).diff hg) K (hBound n)
    change (1+(j:ℝ))^m*‖S.read (sliceSymbol j) (S.read d v)‖≤_
    rw [←ContinuousLinearMap.mul_apply,actualReadSmooth_commute S (slice_bounded j) ((hf n).diff hg),
      ContinuousLinearMap.mul_apply]
    calc
      _≤(1+(j:ℝ))^m*(K*‖S.read (sliceSymbol j) v‖):=
        mul_le_mul_of_nonneg_left ((S.read d).le_of_opNorm_le hb _) (by positivity)
      _≤K*S.resolution.pieces.p (m+1) v/(1+(j:ℝ)):=by
        rw [mul_left_comm,le_div_iff₀ (by positivity)]
        have hp:=S.resolution.pieces.dom (m+1) j v
        rw [pow_succ] at hp
        change (1+(j:ℝ))^m*(1+(j:ℝ))*‖S.read (sliceSymbol j) v‖≤_ at hp
        nlinarith [mul_le_mul_of_nonneg_left hp hK]
      _≤_:=by
        rw [div_le_iff₀ (by positivity),mul_comm (ε/2)]
        rw [div_lt_iff₀ (by positivity)] at hN
        have hnj:(N:ℝ)≤j:=by exact_mod_cast hj
        nlinarith
  have hStrong:=S.strong _ _ hf hg hBound hLim (v:H)
  have hfinite:∀ᶠ n:ℕ in atTop,∀ j∈Finset.range N,
      (1+(j:ℝ))^m*‖S.resolution.pieces.piece j (actualReadSmooth S (f n) (hf n) v-
        actualReadSmooth S g hg v)‖≤ε/2:=by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hc:=(((S.read (sliceSymbol j)).continuous.tendsto _).comp hStrong).sub
      (tendsto_const_nhds (x:=S.read (sliceSymbol j) (S.read g v)))
    have hz:=hc.norm.const_mul ((1+(j:ℝ))^m)
    simp only [sub_self,norm_zero,mul_zero] at hz
    filter_upwards [hz.eventually (eventually_le_nhds (half_pos hε))] with n hn
    simpa [UnitResolution.pieces,JointSpectrum.resolution,actualReadSmooth,map_sub] using hn
  filter_upwards [hfinite] with n hn
  have hp:S.resolution.pieces.p m (actualReadSmooth S (f n) (hf n) v-
      actualReadSmooth S g hg v)≤ε/2:=by
    apply S.resolution.pieces.least
    intro j
    by_cases hj:j<N
    · exact hn j (Finset.mem_range.mpr hj)
    · exact hsmall j (Nat.le_of_not_gt hj) n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (apply_nonneg _ _)]
  exact hp.trans_lt (half_lt_self hε)
#print axioms XuGap.actualReadSmooth_commute
#print axioms XuGap.actualReadSmooth_mem
#print axioms XuGap.actualReadSmooth_p_bound
#print axioms XuGap.actualReadSmooth_sub
#print axioms XuGap.actualReadSmooth_graph_tendsto
end XuGap
