import XuGap.OriginalU06Origin851
import XuGap.ActualPointFormFromWeightedRead
import XuGap.ActualTranslateSeminorm

/-! Actual raw heat form produces a common PointForm, rather than
 assuming PointForm on the reconstructed OS Hilbert space. -/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)
def originalU06OriginCost851:ℝ:=4*2^M.degree*originalU06CutConstant851 M
omit [CompleteSpace H] in
theorem originalU06OriginCost_nonneg851:0≤originalU06OriginCost851 M:=by
  unfold originalU06OriginCost851
  have h:=originalU06CutConstant_nonneg851 M
  positivity
omit [CompleteSpace H] in
theorem originalU06Origin_bound851 (u v:S.resolution.smooth):
    ‖originalU06Origin851 M u v‖≤
      originalU06OriginCost851 M*S.resolution.pieces.p (M.degree+2) u*S.resolution.pieces.p (M.degree+2) v:=by
  let c:=2^M.degree*originalU06CutConstant851 M*S.resolution.pieces.p (M.degree+2) u*S.resolution.pieces.p (M.degree+2) v
  have hc:0≤c:=by unfold c;have h:=originalU06CutConstant_nonneg851 M; positivity
  have hmaj:=originalU06Decay851_pair_summable c hc
  have ht (z:ℕ×ℕ):‖originalU06HeatTerm851 M z.1 z.2 u v‖≤
      c*originalU06Decay851 z.1*originalU06Decay851 z.2:=originalU06HeatTerm851_bound M _ _ _ _
  have hn:Summable (fun z:ℕ×ℕ=>‖originalU06HeatTerm851 M z.1 z.2 u v‖):=
    hmaj.of_nonneg_of_le (fun _=>norm_nonneg _) ht
  change ‖∑' z:ℕ×ℕ,originalU06HeatTerm851 M z.1 z.2 u v‖≤_
  calc
    _≤∑' z:ℕ×ℕ,‖originalU06HeatTerm851 M z.1 z.2 u v‖:=norm_tsum_le_tsum_norm hn
    _≤∑' z:ℕ×ℕ,c*originalU06Decay851 z.1*originalU06Decay851 z.2:=hn.tsum_mono hmaj ht
    _≤4*c:=originalU06Decay851_pair_sum_le c hc
    _=_:=by unfold c originalU06OriginCost851;ring

def originalU06Read851 (x:Momentum):S.resolution.smooth→ₗ⋆[ℂ]S.resolution.smooth→ₗ[ℂ]ℂ where
  toFun u:=(originalU06Origin851 M (S.translate (-x) u)).comp (S.moveCore (-x))
  map_add' u v:=by
    ext w
    change originalU06Origin851 M (S.translate (-x) (u+v)) (S.translate (-x) w)=_
    rw [show S.translate (-x) (u+v)=S.translate (-x) u+S.translate (-x) v from map_add (S.moveCore (-x)) u v,map_add,LinearMap.add_apply]
    rfl
  map_smul' c u:=by
    ext v
    change originalU06Origin851 M (S.translate (-x) (c • u)) (S.translate (-x) v)=_
    rw [show S.translate (-x) (c • u)=c • S.translate (-x) u from map_smul (S.moveCore (-x)) c u,map_smulₛₗ,LinearMap.smul_apply]
    rfl
omit [CompleteSpace H] in
theorem originalU06Read_bound851 (x:Momentum) (u v:S.resolution.smooth):
    ‖originalU06Read851 M x u v‖≤
      originalU06OriginCost851 M*S.resolution.pieces.p (M.degree+2) u*S.resolution.pieces.p (M.degree+2) v:=by
  change ‖originalU06Origin851 M (S.translate (-x) u) (S.translate (-x) v)‖≤_
  simpa only [actualTranslate_p_eq] using originalU06Origin_bound851 M (S.translate (-x) u) (S.translate (-x) v)
omit [CompleteSpace H] in
theorem originalU06Read_cont851 (u v:S.resolution.smooth):Continuous (fun x=>originalU06Read851 M x u v):=by
  let p:=S.resolution.pieces.p (M.degree+2)
  let C:=originalU06OriginCost851 M
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hu:Tendsto (fun y:Momentum=>p (S.translate (-y) u-S.translate (-x) u)) (𝓝 x) (𝓝 0):=
    (actualTranslate_p_cont S (M.degree+2) u (-x)).comp
      (continuous_neg.continuousAt.tendsto)
  have hv:Tendsto (fun y:Momentum=>p (S.translate (-y) v-S.translate (-x) v)) (𝓝 x) (𝓝 0):=
    (actualTranslate_p_cont S (M.degree+2) v (-x)).comp
      (continuous_neg.continuousAt.tendsto)
  refine squeeze_zero (g:=fun y=>C*p (S.translate (-y) u-S.translate (-x) u)*p v+
    C*p u*p (S.translate (-y) v-S.translate (-x) v)) (fun _=>norm_nonneg _) (fun y=>?_ ) ?_
  · let a:=S.translate (-y) u
    let b:=S.translate (-y) v
    let c:=S.translate (-x) u
    let d:=S.translate (-x) v
    let R:=originalU06Origin851 M
    have he:R a b-R c d=R (a-c) b+R c (b-d):=by simp [map_sub]
    change ‖R a b-R c d‖≤_
    rw [he]
    have h1:=originalU06Origin_bound851 M (a-c) b
    have h2:=originalU06Origin_bound851 M c (b-d)
    have hC:p c=p u:=actualTranslate_p_eq S _ _ _
    have hB:p b=p v:=actualTranslate_p_eq S _ _ _
    change ‖R (a-c) b‖≤C*p (a-c)*p b at h1
    change ‖R c (b-d)‖≤C*p c*p (b-d) at h2
    rw [hB] at h1
    rw [hC] at h2
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · simpa using ((hu.const_mul C).mul_const (p v)).add (hv.const_mul (C*p u))

def originalU06PointForm851:PointForm S.resolution.pieces:=
  actualPointForm_fromWeightedRead S (originalU06Read851 M) (originalU06Read_cont851 M)
    (originalU06OriginCost_nonneg851 M) (originalU06Read_bound851 M)
#print axioms XuGap.NativeSchwartz.originalU06Origin_bound851
#print axioms XuGap.NativeSchwartz.originalU06Read_cont851
#print axioms XuGap.NativeSchwartz.originalU06PointForm851
end XuGap.NativeSchwartz
