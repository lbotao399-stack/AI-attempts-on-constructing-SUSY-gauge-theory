import XuGap.ActualCanonicalSeparatedReadZero
import XuGap.ActualShiftSeminormLipschitz
import XuGap.ActualPointFormFromWeightedRead
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} {m:ℕ} {C:ℝ} {b:ContDiffBump (0:ℝ)}
 {T:SeparatedFields J S.resolution.pieces m C b} {l:List J}
 (W:ActualCanonicalSeparatedFamily S T l)
def actualCanonicalReadCost:ℝ:=4*2^W.degree*W.const
omit [CompleteSpace H] in
theorem actualCanonicalReadCost_nonneg:0≤actualCanonicalReadCost W:=by unfold actualCanonicalReadCost;have hW:=W.nonneg; positivity
omit [CompleteSpace H] in
theorem actualCanonicalReadZero_bound (u v:S.resolution.smooth):
    ‖actualCanonicalReadZero W u v‖≤
      actualCanonicalReadCost W*S.resolution.pieces.p (W.degree+2) u*S.resolution.pieces.p (W.degree+2) v:=by
  let c:=2^W.degree*W.const*S.resolution.pieces.p (W.degree+2) u*S.resolution.pieces.p (W.degree+2) v
  have hc:0≤c:=by unfold c;have hW:=W.nonneg; positivity
  have hmaj:=actualCanonicalDecay_pair_summable c hc
  have ht (z:ℕ×ℕ):‖actualCanonicalTerm W z.1 z.2 u v‖≤
      c*actualCanonicalDecay z.1*actualCanonicalDecay z.2:=actualCanonicalTerm_bound W _ _ _ _
  have hn:Summable (fun z:ℕ×ℕ=>‖actualCanonicalTerm W z.1 z.2 u v‖):=
    hmaj.of_nonneg_of_le (fun _=>norm_nonneg _) ht
  change ‖∑' z:ℕ×ℕ,actualCanonicalTerm W z.1 z.2 u v‖≤_
  calc
    _≤∑' z:ℕ×ℕ,‖actualCanonicalTerm W z.1 z.2 u v‖:=norm_tsum_le_tsum_norm hn
    _≤∑' z:ℕ×ℕ,c*actualCanonicalDecay z.1*actualCanonicalDecay z.2:=hn.tsum_mono hmaj ht
    _≤4*c:=actualCanonicalDecay_pair_sum_le c hc
    _=_:=by unfold c actualCanonicalReadCost;ring
def actualCanonicalRead (x:Momentum):S.resolution.smooth→ₗ⋆[ℂ]S.resolution.smooth→ₗ[ℂ]ℂ where
  toFun u:=(actualCanonicalReadZero W (S.translate (-x) u)).comp (S.moveCore (-x))
  map_add' u v:=by
    ext w
    change actualCanonicalReadZero W (S.translate (-x) (u+v)) (S.translate (-x) w)=_
    rw [show S.translate (-x) (u+v)=S.translate (-x) u+S.translate (-x) v from map_add (S.moveCore (-x)) u v,map_add,LinearMap.add_apply]
    rfl
  map_smul' c u:=by
    ext v
    change actualCanonicalReadZero W (S.translate (-x) (c • u)) (S.translate (-x) v)=_
    rw [show S.translate (-x) (c • u)=c • S.translate (-x) u from map_smul (S.moveCore (-x)) c u,map_smulₛₗ,LinearMap.smul_apply]
    rfl
omit [CompleteSpace H] in
theorem actualCanonicalRead_bound (x:Momentum) (u v:S.resolution.smooth):
    ‖actualCanonicalRead W x u v‖≤
      actualCanonicalReadCost W*S.resolution.pieces.p (W.degree+2) u*S.resolution.pieces.p (W.degree+2) v:=by
  change ‖actualCanonicalReadZero W (S.translate (-x) u) (S.translate (-x) v)‖≤_
  simpa only [actualTranslate_p_eq] using actualCanonicalReadZero_bound W (S.translate (-x) u) (S.translate (-x) v)
omit [CompleteSpace H] in
theorem actualCanonicalRead_cont (u v:S.resolution.smooth):Continuous (fun x=>actualCanonicalRead W x u v):=by
  let p:=S.resolution.pieces.p
  let q:=W.degree+2
  let K:=actualCanonicalReadCost W
  let M:=4*K*(p (q+1) u*p q v+p q u*p (q+1) v)
  have h0:0≤K:=actualCanonicalReadCost_nonneg W
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g:=fun y:Momentum=>M*‖y-x‖) (fun _=>norm_nonneg _) (fun y=>?_) ?_
  · let a:=S.translate (-y) u
    let b:=S.translate (-y) v
    let c:=S.translate (-x) u
    let d:=S.translate (-x) v
    let R:=actualCanonicalReadZero W
    have he:R a b-R c d=R (a-c) b+R c (b-d):=by simp [map_sub]
    change ‖R a b-R c d‖≤_
    rw [he]
    have h1:=actualCanonicalReadZero_bound W (a-c) b
    have h2:=actualCanonicalReadZero_bound W c (b-d)
    have ha:p q (a-c)≤4*‖y-x‖*p (q+1) u:=by
      have hh:(-y)-(-x)=-(y-x):=by abel
      simpa only [a,c,hh,norm_neg] using actualTranslate_p_lipschitz S (-y) (-x) q u
    have hb:p q (b-d)≤4*‖y-x‖*p (q+1) v:=by
      have hh:(-y)-(-x)=-(y-x):=by abel
      simpa only [b,d,hh,norm_neg] using actualTranslate_p_lipschitz S (-y) (-x) q v
    have hC:p q c=p q u:=actualTranslate_p_eq S _ _ _
    have hB:p q b=p q v:=actualTranslate_p_eq S _ _ _
    rw [hB] at h1
    rw [hC] at h2
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha h0) (apply_nonneg _ _))
      (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq ?_
    unfold M
    ring
  · have h:Continuous (fun y:Momentum=>‖y-x‖):=by fun_prop
    simpa only [sub_self,norm_zero,mul_zero] using (h.tendsto x).const_mul M
def actualCanonicalPointForm:PointForm S.resolution.pieces:=
  actualPointForm_fromWeightedRead S (actualCanonicalRead W) (actualCanonicalRead_cont W)
    (actualCanonicalReadCost_nonneg W) (actualCanonicalRead_bound W)
#print axioms XuGap.actualCanonicalReadCost_nonneg
#print axioms XuGap.actualCanonicalReadZero_bound
#print axioms XuGap.actualCanonicalRead_bound
#print axioms XuGap.actualCanonicalRead_cont
#print axioms XuGap.actualCanonicalPointForm
end XuGap
