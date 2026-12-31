import TargetReconstruction.Rotation.ConeValues

/-! # Moving the second half of a separated configuration -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} {n : ℕ}

private def idx (v w : Dots V) (z : Space) (j : Fin (v ++ w).length) :
    Fin (v ++ pushed z w).length := j.cast (by simp [pushed])

private def centers (v w : Dots V) (z : Space) (j : Fin (v ++ w).length) :=
  ((v ++ pushed z w).get (idx v w z j)).2

private lemma constant_label (v w : Dots V) (z : Space) (j : Fin (v ++ w).length) :
    ((v ++ pushed z w).get (idx v w z j)).1 = ((v ++ w).get j).1 := by
  simp only [idx,List.get_eq_getElem,Fin.val_cast,List.getElem_append,pushed,List.getElem_map]
  split <;> rfl

private lemma centers_zero (v w : Dots V) :
    centers v w 0 = fun j => ((v ++ w).get j).2 := by
  funext j
  simp [centers,idx]

private lemma centers_smooth (v w : Dots V) : ContDiff ℝ 2 (centers v w) := by
  apply contDiff_pi.mpr
  intro j
  simp only [centers,idx,List.get_eq_getElem,Fin.val_cast,List.getElem_append,pushed,List.getElem_map]
  split
  · exact contDiff_const
  · rename_i hj
    have hlt : j.val < v.length + w.length := lt_of_lt_of_eq j.isLt List.length_append
    let z := (w[j.val - v.length]'(by omega)).2
    have d : ContDiff ℝ 2 (fun a : Space => z + a) := contDiff_const.add contDiff_id
    exact d

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

private lemma continuous_entry (h : RightAngles o G) {v w : Dots V} {z : Space}
    (hw : Ordered 0 (v ++ pushed z w)) :
    ContinuousAt (fun a => dots G (v ++ pushed a w)) z := by
  have len (a : Space) : (v ++ w).length = (v ++ pushed a w).length := by simp [pushed]
  have e (a : Space) : dots G (v ++ pushed a w) =
      G (v ++ w).length (centers v w a) (fun j => ((v ++ w).get j).1) := by
    have aux (u : Dots V) {k : ℕ} (l : k = u.length) :
        dots G u = G k (fun j => (u.get (j.cast l)).2) (fun j => (u.get (j.cast l)).1) := by
      subst l; rfl
    rw [aux _ (len a)]
    unfold centers
    exact congrArg _ (funext (constant_label v w a))
  have l : Function.Injective (centers v w z) := by
    intro i j eq
    have q : idx v w z i = idx v w z j := injective hw eq
    have t := congrArg Fin.val q
    exact Fin.ext t
  simp_rw [e]
  exact (kernel_cont h l _).self_of_nhds.comp (centers_smooth v w).continuous.continuousAt

lemma kernel_continuous (h : RightAngles o G) (c : Fin n → ℂ) {w : Fin n → Dots V}
    (hw : ∀ i, Good 0 (w i)) :
    ContinuousOn (kernel o (dots G) c w) {a | 0 ≤ a 3} := by
  intro a ha
  apply ContinuousAt.continuousWithinAt
  have cf : Continuous flip := by unfold flip; fun_prop
  unfold ContinuousAt kernel pair
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact tendsto_const_nhds.mul ((continuous_entry h (ordered_pair o (hw i)
      ((hw j).push (a := flip a) (by simpa using ha)))).comp cf.continuousAt).tendsto

private lemma smooth_entry (h : RightAngles o G) {v w : Dots V} (hw : Ordered 0 (v ++ w)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ContDiffAt ℝ 2 (fun z => eval G r (v ++ pushed z w)) 0 := by
  let F := fun y => G (v ++ w).length y (fun j => ((v ++ w).get j).1)
  have e (r : ℝ) (z : Space) : eval G r (v ++ pushed z w) = average r F (centers v w z) := by
    rw [eval_length _ _ _ (show (v ++ w).length = _ by simp [pushed])]
    have a := funext (constant_label v w z)
    unfold idx at a
    rw [a]
    rfl
  filter_upwards [(local_average F (kernel_cont h (injective hw) _)).2] with r hr
  simp_rw [e r]
  exact ContDiffAt.comp (g := average r F) (f := centers v w) 0
    (by rw [centers_zero]; exact hr) (centers_smooth v w).contDiffAt

lemma smooth_pair (h : RightAngles o G) (c : Fin n → ℂ) {w : Fin n → Dots V}
    (hw : ∀ i, Good 0 (w i)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ μ, ContDiffAt ℝ 2
      (fun t : ℝ => pair o (eval G r) c w (t • axis μ)) 0 := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    smooth_entry h (ordered_pair o (hw i) (hw j))] with r hr μ
  have a : ContDiffAt ℝ 2 (pair o (eval G r) c w) 0 :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => contDiffAt_const.mul (hr i j)
  exact ContDiffAt.comp (g := pair o (eval G r) c w) (f := fun u : ℝ => u • axis μ)
    0 (by simpa using a) (by fun_prop)

lemma cone_pair (h : EuclideanCone o G) (c : Fin n → ℂ) {w : Fin n → Dots V}
    {r : ℝ} (hw : ∀ i, Good r (w i)) :
    0 ≤ (∑ μ, iteratedDeriv 2 (fun t : ℝ => pair o (eval G r) c w (t • axis μ)) 0).re := by
  simpa only [pair,eval,smear_append,form,axis] using
    h _ c _ _ _ (fun i => (hw i).past) (fun i => mirror o r (w i)) (fun a i => move r a (w i))

end
end TargetReconstruction.Rotation.Cone
