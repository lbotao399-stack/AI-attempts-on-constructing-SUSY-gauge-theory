import XuGap.OriginalU06RNExplicitField851
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology
open scoped SchwartzMap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M N:OriginalU06HeatFamily851 S)

def originalU06RNGraphCost851 (f:SpaceTest) (r:ℕ):ℝ :=
    2*(originalU06ExplicitTestConstant851 M f (r+M.degree)*2^M.degree)
def originalU06RNGraphOrder851 (r:ℕ):ℕ := r+M.degree+2

omit [CompleteSpace H] in
theorem originalU06RNGraphCost_nonneg851 (f:SpaceTest) (r:ℕ):
    0≤originalU06RNGraphCost851 M f r:=by
  unfold originalU06RNGraphCost851
  have h:=originalU06ExplicitTestConstant_nonneg851 M f (r+M.degree)
  positivity

theorem originalU06RNGraphBound851 (f:SpaceTest) (r:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p r ((originalU06RNFullRegister851 M f).act v)≤
      originalU06RNGraphCost851 M f r*S.resolution.pieces.p (originalU06RNGraphOrder851 M r) v:=by
  rw [←originalU06RNExplicitRegister_act851]
  exact (originalU06RNExplicitRegister851 M f).bound r v

omit [CompleteSpace H] in
theorem originalU06RNGraphCost_cont851 (r:ℕ): Continuous (fun f:SpaceTest=>originalU06RNGraphCost851 M f r):=by
  unfold originalU06RNGraphCost851
  exact continuous_const.mul ((originalU06ExplicitTestConstant_cont851 M (r+M.degree)).mul continuous_const)

omit [CompleteSpace H] in
theorem originalU06RNGraphCost_zero851 (r:ℕ): originalU06RNGraphCost851 M 0 r=0:=by
  simp [originalU06RNGraphCost851,originalU06ExplicitTestConstant_zero851]

theorem originalU06RNProductDiff851 (f f' g g':SpaceTest) (r:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p r
      ((originalU06RNFullRegister851 M f).act ((originalU06RNFullRegister851 N g).act v)-
       (originalU06RNFullRegister851 M f').act ((originalU06RNFullRegister851 N g').act v))≤
    originalU06RNGraphCost851 M f r*originalU06RNGraphCost851 N (g-g') (originalU06RNGraphOrder851 M r)*
       S.resolution.pieces.p (originalU06RNGraphOrder851 N (originalU06RNGraphOrder851 M r)) v+
    originalU06RNGraphCost851 M (f-f') r*originalU06RNGraphCost851 N g' (originalU06RNGraphOrder851 M r)*
       S.resolution.pieces.p (originalU06RNGraphOrder851 N (originalU06RNGraphOrder851 M r)) v:=by
  let A:=(originalU06RNFullRegister851 M f).act
  let A':=(originalU06RNFullRegister851 M f').act
  let B:=(originalU06RNFullRegister851 N g).act
  let B':=(originalU06RNFullRegister851 N g').act
  let p:=S.resolution.pieces.p
  have hEq:A (B v)-A' (B' v)=A (B v-B' v)+(A (B' v)-A' (B' v)):=by rw [map_sub];abel
  change p r (A (B v)-A' (B' v))≤_
  rw [hEq]
  refine (map_add_le_add _ _ _).trans (add_le_add ?_ ?_)
  · refine (originalU06RNGraphBound851 M f r (B v-B' v)).trans ?_
    have h:=originalU06RNFieldGraphDiff851 N g g' (originalU06RNGraphOrder851 M r) v
    exact (mul_le_mul_of_nonneg_left h (originalU06RNGraphCost_nonneg851 M f r)).trans_eq (by unfold originalU06RNGraphCost851 originalU06RNGraphOrder851;ring)
  · refine (originalU06RNFieldGraphDiff851 M f f' r (B' v)).trans ?_
    have h:=originalU06RNGraphBound851 N g' (originalU06RNGraphOrder851 M r) v
    exact (mul_le_mul_of_nonneg_left h (originalU06RNGraphCost_nonneg851 M (f-f') r)).trans_eq (by unfold originalU06RNGraphCost851 originalU06RNGraphOrder851;ring)

theorem originalU06RNProductTestTendsto851 {f g:SpaceTest} {F G:ℕ→SpaceTest}
    (hF:Tendsto F atTop (𝓝 f)) (hG:Tendsto G atTop (𝓝 g)) (v:S.resolution.smooth):
    Tendsto (fun i=>((originalU06RNFullRegister851 M (F i)).act ((originalU06RNFullRegister851 N (G i)).act v):H))
      atTop (𝓝 ((originalU06RNFullRegister851 M f).act ((originalU06RNFullRegister851 N g).act v):H)):=by
  let r:=2
  let s:=originalU06RNGraphOrder851 M r
  let q:=S.resolution.pieces.p (originalU06RNGraphOrder851 N s) v
  have hF0:Tendsto (fun i=>F i-f) atTop (𝓝 (0:SpaceTest)):=by simpa using hF.sub_const f
  have hG0:Tendsto (fun i=>G i-g) atTop (𝓝 (0:SpaceTest)):=by simpa using hG.sub_const g
  have h1:Tendsto (fun i=>originalU06RNGraphCost851 M (F i) r) atTop (𝓝 (originalU06RNGraphCost851 M f r)):=
    (originalU06RNGraphCost_cont851 M r).continuousAt.tendsto.comp hF
  have h2:Tendsto (fun i=>originalU06RNGraphCost851 N (G i-g) s) atTop (𝓝 0):=by simpa only [originalU06RNGraphCost_zero851] using (originalU06RNGraphCost_cont851 N s).continuousAt.tendsto.comp hG0
  have h3:Tendsto (fun i=>originalU06RNGraphCost851 M (F i-f) r) atTop (𝓝 0):=by simpa only [originalU06RNGraphCost_zero851] using (originalU06RNGraphCost_cont851 M r).continuousAt.tendsto.comp hF0
  have ht:Tendsto (fun i=>2*(originalU06RNGraphCost851 M (F i) r*originalU06RNGraphCost851 N (G i-g) s*q+
    originalU06RNGraphCost851 M (F i-f) r*originalU06RNGraphCost851 N g s*q)) atTop (𝓝 0):=by
    simpa only [mul_zero,zero_mul,add_zero] using (((h1.mul h2).mul_const q).add ((h3.mul_const (originalU06RNGraphCost851 N g s)).mul_const q)).const_mul (2:ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _=>norm_nonneg _) (fun i=>?_ ) ht
  exact (S.resolution.norm_bound _).trans (mul_le_mul_of_nonneg_left (originalU06RNProductDiff851 M N (F i) f (G i) g 2 v) (by positivity))

theorem originalU06RNLocalityTest851 {f g:SpaceTest} {F G:ℕ→SpaceTest}
    (hF:Tendsto F atTop (𝓝 f)) (hG:Tendsto G atTop (𝓝 g)) (e:ℂ)
    (hLoc:∀ i,(originalU06RNFullRegister851 M (F i)).act*(originalU06RNFullRegister851 N (G i)).act=
      e•((originalU06RNFullRegister851 N (G i)).act*(originalU06RNFullRegister851 M (F i)).act)):
    (originalU06RNFullRegister851 M f).act*(originalU06RNFullRegister851 N g).act=
      e•((originalU06RNFullRegister851 N g).act*(originalU06RNFullRegister851 M f).act):=by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have h1:=originalU06RNProductTestTendsto851 M N hF hG v
  have h2:=(originalU06RNProductTestTendsto851 N M hG hF v).const_smul e
  have he:∀ i,((originalU06RNFullRegister851 M (F i)).act ((originalU06RNFullRegister851 N (G i)).act v):H)=
      e•((originalU06RNFullRegister851 N (G i)).act ((originalU06RNFullRegister851 M (F i)).act v):H):=by
    intro i
    exact congrArg (fun A:Module.End ℂ S.resolution.smooth=>(A v:H)) (hLoc i)
  exact tendsto_nhds_unique h1 (h2.congr fun i=>(he i).symm)

#print axioms originalU06RNProductDiff851
#print axioms originalU06RNProductTestTendsto851
#print axioms originalU06RNLocalityTest851
end
end XuGap.NativeSchwartz
