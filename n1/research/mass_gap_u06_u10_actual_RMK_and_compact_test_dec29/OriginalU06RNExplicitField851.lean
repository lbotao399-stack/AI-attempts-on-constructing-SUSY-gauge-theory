import XuGap.OriginalU06RNWardTestLimit851
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology
open scoped SchwartzMap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)

theorem originalU06RNColumn_zero851 (j:ℕ):
    (originalU06RNFullRegister851 M 0).cols j=0:=by
  simpa only [sub_self] using originalU06RNColumn_sub851 M 0 0 j

omit [CompleteSpace H] in
theorem originalU06RNTestBudget_nonneg851 (f:SpaceTest) (r j:ℕ):
    0≤originalU06RNTestBudget851 M f r j:=by
  unfold originalU06RNTestBudget851
  have h:=originalU06ExplicitTestConstant_nonneg851 M f (r+M.degree)
  positivity

def originalU06RNExplicitRegister851 (f:SpaceTest):ActualRNFullFieldRegister S.resolution where
  cols:=(originalU06RNFullRegister851 M f).cols
  m:=2+M.degree
  K:=2*(originalU06ExplicitTestConstant851 M f (2+M.degree)*2^M.degree)
  Knonneg:=by have h:=originalU06ExplicitTestConstant_nonneg851 M f (2+M.degree);positivity
  Kbound:=by
    intro j
    have h:=originalU06RNColumnNormDiff851 M f 0 j
    rw [originalU06RNColumn_zero851,sub_zero,sub_zero] at h
    exact h.trans_eq (by ring)
  M:=fun r=>r+M.degree
  L:=fun r=>originalU06ExplicitTestConstant851 M f (r+M.degree)*2^M.degree
  Lnonneg:=by intro r;have h:=originalU06ExplicitTestConstant_nonneg851 M f (r+M.degree);positivity
  Lbound:=by
    intro r j k
    have h:=originalU06RNColumn_weightDiff851 M f 0 r j k
    simpa only [originalU06RNColumn_zero851,sub_zero] using h

theorem originalU06RNExplicitRegister_act851 (f:SpaceTest):
    (originalU06RNExplicitRegister851 M f).act=(originalU06RNFullRegister851 M f).act:=by
  ext v
  rfl

theorem originalU06RNFieldAction_sub851 (f g:SpaceTest):
    (originalU06RNFullRegister851 M (f-g)).act=
     (originalU06RNFullRegister851 M f).act-(originalU06RNFullRegister851 M g).act:=by
  let F:=originalU06RNFullRegister851 M f
  let G:=originalU06RNFullRegister851 M g
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (∑' j,(originalU06RNFullRegister851 M (f-g)).cols j (S.resolution.band j v))=
     (∑' j,F.cols j (S.resolution.band j v))-(∑' j,G.cols j (S.resolution.band j v))
  simp_rw [originalU06RNColumn_sub851,ContinuousLinearMap.sub_apply]
  exact (actualRNFieldColumn_summable S.resolution F.cols F.m F.K F.Knonneg F.Kbound v).tsum_sub
    (actualRNFieldColumn_summable S.resolution G.cols G.m G.K G.Knonneg G.Kbound v)

theorem originalU06RNFieldGraphDiff851 (f g:SpaceTest) (r:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p r ((originalU06RNFullRegister851 M f).act v-
        (originalU06RNFullRegister851 M g).act v)≤
      2*(originalU06ExplicitTestConstant851 M (f-g) (r+M.degree)*2^M.degree)*
        S.resolution.pieces.p (r+M.degree+2) v:=by
  rw [←LinearMap.sub_apply,←originalU06RNFieldAction_sub851,←originalU06RNExplicitRegister_act851]
  exact (originalU06RNExplicitRegister851 M (f-g)).bound r v

#print axioms originalU06RNExplicitRegister851
#print axioms originalU06RNExplicitRegister_act851
#print axioms originalU06RNFieldAction_sub851
#print axioms originalU06RNFieldGraphDiff851
end
end XuGap.NativeSchwartz
