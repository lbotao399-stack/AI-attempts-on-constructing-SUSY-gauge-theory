import TargetReconstruction.Rotation.ConeWords
import TargetReconstruction.Rotation.ConeSmooth

/-! # Translation invariance, reflection and positivity at points -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {n : ℕ} {r : ℝ}

lemma eval_length (G : Points V) (r : ℝ) (w : Dots V) {k : ℕ} (e : k = w.length) :
    eval G r w = average r (fun y => G k y (fun j => (w.get (j.cast e)).1))
      (fun j => (w.get (j.cast e)).2) := by subst e; exact eval_eq _ _ _

private lemma dots_length (G : Points V) (w : Dots V) {k : ℕ} (e : k = w.length) :
    dots G w = G k (fun j => (w.get (j.cast e)).2) (fun j => (w.get (j.cast e)).1) := by
  subst e; rfl

private lemma blob_compact (r : ℝ) (z : Space) : HasCompactSupport (blob r z) := by
  refine exists_compact_iff_hasCompactSupport.mp ⟨Metric.closedBall z |r|,isCompact_closedBall _ _,fun x hx => ?_⟩
  simp only [Metric.mem_closedBall,dist_eq_norm,not_le] at hx
  simp [bump_zero _ hx.le]

private lemma separation {w : Dots V} (hw : Ordered r w)
    {y : Fin w.length → Space}
    (hy : density r (y - fun j => (w.get j).2) ≠ 0) : Function.Injective y := by
  have l (j : Fin w.length) : |y j 3 - (w.get j).2 3| ≤ |r| := by
    have s := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mp (density_bound hy) j
    simpa using (PiLp.norm_apply_le _ 3).trans s
  intro i j e
  have b := congrArg (fun x : Space => x 3) e
  by_contra n
  rcases lt_or_gt_of_ne n with a|a
  · linarith [List.pairwise_iff_get.mp hw i j a,(abs_le.mp (l i)).1,(abs_le.mp (l j)).2]
  · linarith [List.pairwise_iff_get.mp hw j i a,(abs_le.mp (l j)).1,(abs_le.mp (l i)).2]

private lemma invariant (h : RightAngles o G) (w : Dots V) (hw : Ordered r w) (a : Space) :
    eval G r (pushed a w) = eval G r w := by
  letI : (volume : Measure (Fin w.length → Space)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.pi (fun _ : Fin w.length => (volume : Measure Space))).IsAddHaarMeasure
  rw [eval_length _ _ _ (show w.length = (pushed a w).length by simp [pushed]),
    eval_eq,average_eq,average_eq,← integral_add_right_eq_self _ (fun _ => a)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [pushed,List.get_eq_getElem,Fin.coe_cast,List.getElem_map]
  have e : y + (fun _ => a) - (fun j => w[j.val].2 + a) = y - fun j => w[j.val].2 := by
    ext j; simp
  rw [e]
  by_cases hy : density r (y - fun j => (w.get j).2) = 0
  · simp [List.get_eq_getElem] at hy
    rw [hy]; simp
  · rw [show y + (fun _ => a) = fun j => y j + a by rfl, h.translation _ _ _ _ (separation hw hy)]

lemma smear_pos (h : RightAngles o G) (r : ℝ) : Laws o r (eval G r) := by
  refine ⟨invariant h, fun n c w hw => ?_⟩
  have a := h.positive n c _ _ (fun i => (hw i).past) (fun i => mirror o r (w i))
  simpa only [pair,push_zero,eval,smear_append,form] using a

lemma pair_lim (h : RightAngles o G) (c : Fin n → ℂ) {w : Fin n → Dots V}
    (hw : ∀ i, Good 0 (w i)) (z : Space) (hz : z 3 ≤ 0) :
    Tendsto (fun r => pair o (eval G r) c w z) (𝓝[>] 0) (𝓝 (pair o (dots G) c w z)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_const_nhds.mul (eval_lim h (ordered_pair o (hw i) ((hw j).push hz)))

lemma point_pos (h : RightAngles o G) : Laws o 0 (dots G) := by
  refine ⟨fun w hw a => ?_, fun n c w hw => ?_⟩
  · rw [dots_length _ _ (show w.length = (pushed a w).length by simp [pushed])]
    simpa [dots,pushed,List.get_eq_getElem] using
      h.translation _ a _ (fun i => (w.get i).1) (injective hw)
  · apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (pair_lim h c hw 0 le_rfl))
    filter_upwards [eventually_all.mpr fun i => good_eventually ((good_iff _).mp (hw i))]
      with r hr using (smear_pos h r).pos n c w hr

private lemma labels {k : ℕ} {x : Fin k → Space} (hx : Function.Injective x) (a b : Fin k → V)
    (h : ∀ i, IsNull G (a i - b i)) : G k x a = G k x b := by
  classical
  suffices ∀ s : Finset (Fin k), G k x (s.piecewise a b) = G k x b by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.piecewise_insert, ← ih, ← sub_eq_zero]
    nth_rw 2 [← Function.update_eq_self j (s.piecewise a b)]
    rw [← (G k x).map_update_sub, Finset.piecewise_eq_of_notMem _ _ _ hj]
    exact h j k j _ x hx

lemma adjoint (h : RightAngles o G) {v w : Dots V} (hv : Good 0 v) (hw : Good 0 w) :
    conj (dots G (mirrored o v ++ w)) = dots G (mirrored o w ++ v) := by
  have b : ∀ᶠ r in 𝓝[>] (0:ℝ), conj (eval G r (mirrored o v ++ w)) =
      eval G r (mirrored o w ++ v) := by
    filter_upwards [good_eventually ((good_iff _).mp hv), good_eventually ((good_iff _).mp hw)]
      with r rv rw'
    have ordered : Decreasing (smear r (mirrored o v ++ w)) := by
      refine ⟨?_,?_⟩
      · intro i hi
        obtain ⟨d,_,rfl⟩ := List.mem_map.mp hi
        exact blob_compact r d.2
      · apply List.pairwise_map.mpr
        exact (ordered_pair o rv rw').imp fun {a b} l x hx y hy => by
          linarith [(abs_le.mp (blob_support hx)).1,(abs_le.mp (blob_support hy)).2]
    rw [eval,← h.real _ _ ordered (mirror o r _)]
    change eval G r _ = _
    have m : mirrored o (mirrored o v ++ w) =
        mirrored o w ++ v.map (fun p => (o.star (o.star p.1), p.2)) := by
      simp [mirrored,List.map_reverse,Function.comp_def]
    rw [m]
    let u := mirrored o w ++ v
    rw [eval_length _ _ _ (show u.length = _ by simp [u]),eval_eq,average_eq,average_eq]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    have a : ∀ j : Fin u.length,
        ((mirrored o w ++ v.map (fun p => (o.star (o.star p.1),p.2))).get
          (j.cast (by simp [u]))).2 = (u.get j).2 ∧
        IsNull G (((mirrored o w ++ v.map (fun p => (o.star (o.star p.1),p.2))).get
          (j.cast (by simp [u]))).1 - (u.get j).1) := by
      intro j
      simp only [u,List.get_eq_getElem,Fin.coe_cast,List.getElem_append,List.getElem_map]
      split
      · refine ⟨rfl,?_⟩
        rw [sub_self]; intro k i a x _; exact (G k x).map_coord_zero i (Function.update_self ..)
      · exact ⟨rfl,h.star_star _⟩
    simp only [fun j => (a j).1]
    by_cases hy : density r (y - fun j => (u.get j).2) = 0
    · rw [hy]; simp
    exact congrArg _ (labels (separation (ordered_pair o rw' rv) hy) _ _ (fun j => (a j).2))
  exact tendsto_nhds_unique_of_eventuallyEq
    ((continuous_star.tendsto _).comp (eval_lim h (ordered_pair o hv hw)))
    (eval_lim h (ordered_pair o hw hv)) b

end
end TargetReconstruction.Rotation.Cone
