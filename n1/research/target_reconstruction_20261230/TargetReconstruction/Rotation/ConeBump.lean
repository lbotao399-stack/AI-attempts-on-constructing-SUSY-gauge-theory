import TargetReconstruction.Rotation.ConeKernel

/-! # Radial test functions and past words -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type}
open Metric

private def cut (r : ℝ) (x : Space) := Real.smoothTransition (r^2 - ‖x‖^2)
def bump (r : ℝ) (x : Space) := cut r x / ∫ y, cut r y

private lemma cut_diff (r : ℝ) : ContDiff ℝ ∞ (cut r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma bump_diff (r : ℝ) : ContDiff ℝ ∞ (bump r) := (cut_diff r).div_const _

private lemma cut_zero {r : ℝ} (x : Space) (l : |r| ≤ ‖x‖) : cut r x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (by nlinarith [sq_abs r,abs_nonneg r]))

lemma bump_zero {r : ℝ} (x : Space) (l : |r| ≤ ‖x‖) : bump r x = 0 := by
  rw [bump,cut_zero x l,zero_div]

lemma bump_nonneg (r : ℝ) (x : Space) : 0 ≤ bump r x :=
  div_nonneg (Real.smoothTransition.nonneg _) (integral_nonneg fun _ => Real.smoothTransition.nonneg _)

lemma bump_one {r : ℝ} (hr : 0 < r) : ∫ x, bump r x = 1 := by
  have k : HasCompactSupport (cut r) :=
    exists_compact_iff_hasCompactSupport.mp ⟨closedBall 0 |r|, isCompact_closedBall _ _,fun x hx =>
      cut_zero x (by simp only [mem_closedBall,dist_zero_right,not_le] at hx; exact hx.le)⟩
  have i := (cut_diff r).continuous.integrable_of_hasCompactSupport (μ := volume) k
  have p := integral_pos_of_integrable_nonneg_nonzero (x := 0) (cut_diff r).continuous i
    (fun _ => Real.smoothTransition.nonneg _) (by
      simp [cut,Real.smoothTransition.zero_iff_nonpos,hr.ne'])
  unfold bump
  rw [integral_div,div_self p.ne']

lemma bump_neg (r : ℝ) (x : Space) : bump r (-x) = bump r x := by simp [bump,cut]

private lemma norm_flip (x : Space) : ‖flip x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : i = 3
  · simp [e]
  · simp [flip,e]

lemma bump_flip (r : ℝ) (x : Space) : bump r (flip x) = bump r x := by
  simp only [bump,cut,norm_flip]

private lemma compact (r : ℝ) (z : Space) :
    HasCompactSupport (fun x : Space => (bump r (x-z) : ℂ)) :=
  exists_compact_iff_hasCompactSupport.mp ⟨closedBall z |r|,isCompact_closedBall _ _,fun x hx => by
    simp only [mem_closedBall,dist_eq_norm,not_le] at hx
    rw [bump_zero _ hx.le,ofReal_zero]⟩

def blob (r : ℝ) (z : Space) : Test :=
  (compact r z).toSchwartzMap (Complex.ofRealCLM.contDiff.comp
    ((bump_diff r).comp (contDiff_id.sub contDiff_const)))

@[simp] lemma blob_apply (r : ℝ) (x z : Space) : blob r z x = bump r (x-z) := rfl

lemma blob_support {r : ℝ} {z x : Space} (hx : x ∈ tsupport (blob r z)) :
    |x 3 - z 3| ≤ |r| := by
  have k : tsupport (blob r z) ⊆ closedBall z |r| := by
    refine closure_minimal (fun a ha => ?_) isClosed_closedBall
    by_contra hn
    simp only [mem_closedBall,dist_eq_norm,not_le] at hn
    exact ha (by simp [bump_zero _ hn.le])
  have le := k hx
  rw [mem_closedBall,dist_eq_norm] at le
  simpa using (PiLp.norm_apply_le (x-z) 3).trans le

def smear (r : ℝ) (w : Dots V) : Word V := w.map fun e => (e.1,blob r e.2)

@[simp] lemma smear_append (r : ℝ) (w u : Dots V) :
    smear r (w ++ u) = smear r w ++ smear r u := List.map_append

lemma mirror [AddCommGroup V] [Module ℂ V] (o : Ops V) (r : ℝ) (w : Dots V) :
    Reflected o (smear r w) (smear r (mirrored o w)) := by
  simp only [Reflected,smear,mirrored,List.map_reverse,List.reverse_reverse,
    List.map_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  intro e _
  simp [← flip_sub,bump_flip]

lemma move (r : ℝ) (a : Space) (w : Dots V) :
    Moved a (smear r w) (smear r (pushed a w)) := by
  simp only [Moved,smear,pushed,List.map_map,List.forall₂_map_left_iff,
    List.forall₂_map_right_iff,List.forall₂_same]
  intro e _
  simp

def Ordered (r : ℝ) (w : Dots V) :=
  w.Pairwise fun e d => d.2 3 + 2*|r| < e.2 3

def Good (r : ℝ) (w : Dots V) :=
  Ordered r w ∧ ∀ e ∈ w, e.2 3 + |r| < 0

lemma Good.past {r : ℝ} {w : Dots V} (h : Good r w) : Past (smear r w) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp he
    exact compact r d.2
  · apply List.pairwise_map.mpr
    exact h.1.imp fun {a b} l x hx y hy => by
      linarith [(abs_le.mp (blob_support hx)).1,(abs_le.mp (blob_support hy)).2]
  · intro e he x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    linarith [h.2 _ hd,(abs_le.mp (blob_support hx)).2]

lemma good_eventually {w : Dots V} (h : Below w) : ∀ᶠ r in 𝓝[>] (0:ℝ), Good r w := by
  have u : Tendsto (fun r : ℝ => |r|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have a : ∀ᶠ r in 𝓝[>] (0:ℝ), Ordered r w := by
    simp only [Ordered,List.pairwise_iff_get]
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h' : i < j
    · have p := List.pairwise_iff_get.mp h.1 i j h'
      have v := u.eventually (gt_mem_nhds (show 0 < ((w.get i).2 3 - (w.get j).2 3)/2 by linarith))
      exact v.mono fun r hr _ => by linarith
    · exact .of_forall fun _ h => (h' h).elim
  have b : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ e ∈ w, e.2 3 + |r| < 0 := by
    refine (Filter.eventually_all_finite w.finite_toSet).mpr fun e he => ?_
    exact (u.eventually (gt_mem_nhds (neg_pos.mpr (h.2 e he)))).mono fun r hr => by linarith
  exact a.and b

end
end TargetReconstruction.Rotation.Cone
