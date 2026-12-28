import XuGap.ActualContinuumSmearShift
import XuGap.ActualEvenProductCommute
import XuGap.ApartRegions
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace SchwartzMap ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)

theorem actualContinuumSmear_adjoint (i : ι) (f g : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum→ℂ)) (hg : HasCompactSupport (⇑g : Momentum→ℂ))
    (h : ∀ x, g x=star (f x)) :
    (X.fields.smear (X.fields.conjugate i) g).act = (X.fields.smear i f).back := by
  apply LinearMap.ext
  intro v
  let A := (X.fields.smear (X.fields.conjugate i) g).act v
  let B := (X.fields.smear i f).back v
  change A=B
  have ht (u : S.resolution.smooth) : ⟪(u:H),(A:H)⟫_ℂ=⟪(u:H),(B:H)⟫_ℂ := by
    unfold A B
    rw [← (X.fields.smear i f).formal,← inner_conj_symm ((X.fields.smear i f).act u:H) (v:H),
      X.fields.sample i f hf,X.fields.sample _ g hg]
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    rw [h,X.fields.adjoint,map_mul]
    rfl
  have hz : ⟪((A-B:S.resolution.smooth):H),((A-B:S.resolution.smooth):H)⟫_ℂ=0 := by
    rw [Submodule.coe_sub,inner_sub_right,← Submodule.coe_sub,ht,sub_self]
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp hz))

theorem actualContinuumSmear_shift_tsupport (f : SpaceTest) (x : Momentum) {r : ℝ}
    (hf : tsupport f ⊆ closedBall 0 r) :
    tsupport (actualTestShift x f) ⊆ closedBall x r := by
  apply closure_minimal
  rw [actualTestShift_support]
  rintro y ⟨z,hz,rfl⟩
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  simpa only [mem_closedBall,dist_zero_right] using hf (subset_closure hz)
  exact isClosed_closedBall

theorem actualApart_ray_radius (r : ℝ) {K V : Set Momentum} (hK : IsCompact K)
    (hV : IsCompact V) : ∀ᶠ j : ℕ in atTop, ∀ x∈K,
    apart (closedBall (spaceRay j+x) r) V := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s:=K))
  obtain ⟨N,hN⟩ := hV.exists_bound_of_continuousOn (continuousOn_id (s:=V))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (3*(r+M+N)))] with j hj
  intro x hx
  apply apart_mono (equal_time_balls (x:=spaceRay j) (y:=0) (r:=r+M) (s:=N)
    (by simp [spaceRay]) ?_)
  · intro y hy
    rw [mem_closedBall] at hy ⊢
    have hh : dist (spaceRay j+x) (spaceRay j)≤M := by
      rw [dist_eq_norm,add_sub_cancel_left]
      exact hM x hx
    exact (dist_triangle _ _ _).trans (add_le_add hy hh)
  · exact fun y hy => mem_closedBall.mpr (by rw [dist_zero_right]; exact hN _ hy)
  · rw [sub_zero]
    have h : (j:ℝ)≤‖spaceRay j‖ := by
      simpa [spaceRay] using PiLp.norm_apply_le (spaceRay j) 1
    exact hj.trans_le h

theorem actualContinuumEvenProduct_far (i : ι) (f g : SpaceTest)
    (hf : HasCompactSupport (⇑f:Momentum→ℂ)) (hg : HasCompactSupport (⇑g:Momentum→ℂ))
    (r : ℝ)
    (hfR : tsupport f ⊆ closedBall 0 r) (hgR : tsupport g ⊆ closedBall 0 r)
    (c : ℂ) (a : X.fields.fields univ) (K : Set Momentum) (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, ∀ x∈K,
    Commute (S.shiftCore (spaceRay n+x) (X.fields.smear i f).act *
      S.shiftCore (spaceRay n+x) (X.fields.smear (X.fields.conjugate i) g).act-c • 1) a.val.act := by
  obtain ⟨j,k,hk,hku,ha⟩ := a.property
  have ht := actualApart_ray_radius r hK (show IsCompact (tsupport k) from hk)
  filter_upwards [ht] with n hn
  intro x hx
  let y := spaceRay n+x
  let s : ℂ := if X.fields.parity i && X.fields.parity j then -1 else 1
  have hsq : s*s=1 := by unfold s; split <;> norm_num
  have hapart : apart (closedBall y r) (tsupport k) := hn x hx
  have hfA := actualContinuumSmear_shift X i f hf y
  have hgA := actualContinuumSmear_shift X (X.fields.conjugate i) g hg y
  rw [← hfA,← hgA,ha]
  apply actualCenteredProduct_commute _ _ _ s c hsq
  · have h := X.fields.localPair i j (actualTestShift y f) k
      (actualTestShift_compact f hf y) hk
      (apart_mono hapart (actualContinuumSmear_shift_tsupport f y hfR) (Subset.rfl))
    unfold s
    split <;> simp_all [neg_one_smul ℂ]
    exact (neg_one_smul ℂ _).symm
  · have h := X.fields.localPair (X.fields.conjugate i) j (actualTestShift y g) k
      (actualTestShift_compact g hg y) hk
      (apart_mono hapart (actualContinuumSmear_shift_tsupport g y hgR) (Subset.rfl))
    rw [X.fields.same i] at h
    unfold s
    split <;> simp_all [neg_one_smul ℂ]
    exact (neg_one_smul ℂ _).symm

#print axioms XuGap.actualApart_ray_radius
#print axioms XuGap.actualContinuumSmear_adjoint
#print axioms XuGap.actualContinuumSmear_shift_tsupport
#print axioms XuGap.actualContinuumEvenProduct_far
end XuGap
