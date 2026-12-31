import TargetReconstruction.Periodic.PointSupport

/-! # The laws of the limiting values -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Point
variable {V : Type}

variable {w w' u u' : Word V}

theorem slot {v v' : V} {f g l : Test} (h : Decreasing (u ++ (v,f) :: u'))
    (h' : Decreasing (u ++ (v,g) :: u')) (hl : tsupport l ⊆ tsupport f ∪ tsupport g) :
    Decreasing (u ++ (v',l) :: u') := by
  simp only [Decreasing,List.forall_mem_append,List.forall_mem_cons,List.pairwise_append,
    List.pairwise_cons] at h h' ⊢
  refine ⟨⟨h.1.1, ?_, h.1.2.2⟩,h.2.1,⟨?_,h.2.2.1.2⟩,?_⟩
  · exact (h.1.2.1.isCompact.union h'.1.2.1.isCompact).of_isClosed_subset (isClosed_tsupport _) hl
  · intro e he x hx
    rcases hl hx with hx|hx
    · exact h.2.2.1.1 e he x hx
    · exact h'.2.2.1.1 e he x hx
  · intro e he
    refine ⟨?_,h.2.2.2 e he |>.2⟩
    intro x hx y hy
    rcases hl hy with hy|hy
    · exact (h.2.2.2 e he).1 x hx y hy
    · exact (h'.2.2.2 e he).1 x hx y hy

theorem label {v : V} {f : Test} (h : Decreasing (u ++ (v,f) :: u')) (v' : V) :
    Decreasing (u ++ (v',f) :: u') := slot h h Set.subset_union_left

theorem twice (x : Space) : mirror 3 (mirror 3 x) = x := by
  ext i; simp only [mirror_apply]; split <;> simp

theorem reflected_mem {f g : Test} (h : ∀ x, g (TargetReconstruction.flip x) = conj (f x))
    {x : Space} (hx : x ∈ tsupport g) : mirror 3 x ∈ tsupport f := by
  apply (show tsupport g ⊆ mirror 3 ⁻¹' tsupport f from ?_) hx
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage (mirror 3).continuous)
  intro y hy
  apply subset_tsupport
  have he := h (mirror 3 y)
  rw [flip_eq_mirror,twice] at he
  exact fun hz => hy (by rw [he,hz,map_zero])

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {S : ℕ → Word V → ℂ} {d : ℕ → ℝ}

theorem reflected_dec (h : Decreasing w) (hr : Reflected o w w') :
    Decreasing w' ∧ ∀ e ∈ w', ∃ f ∈ w, ∀ x ∈ tsupport e.2, mirror 3 x ∈ tsupport f.2 := by
  have hr' := List.forall₂_iff_get.mp hr
  have ht (i : Fin w'.reverse.length) :
      ∀ x ∈ tsupport (w'.reverse.get i).2,
        mirror 3 x ∈ tsupport (w.get (Fin.cast hr'.1.symm i)).2 :=
    fun _ hx => reflected_mem (hr'.2 i.val (by rw [hr'.1]; exact i.isLt) i.isLt).2 hx
  have hs : ∀ e ∈ w', ∃ f ∈ w, ∀ x ∈ tsupport e.2, mirror 3 x ∈ tsupport f.2 := by
    intro e he
    obtain ⟨i,rfl⟩ := List.get_of_mem (List.mem_reverse.mpr he)
    exact ⟨_,List.get_mem _ _,ht i⟩
  refine ⟨⟨?_,?_⟩,hs⟩
  · intro e he
    obtain ⟨f,hf,hm⟩ := hs e he
    exact ((h.1 f hf).isCompact.image (mirror 3).continuous).of_isClosed_subset
      (isClosed_tsupport _) fun x hx => ⟨_,hm _ hx,twice x⟩
  · rw [← List.reverse_reverse w',List.pairwise_reverse,List.pairwise_iff_get]
    intro i j hij x hx y hy
    have hh := List.pairwise_iff_get.mp h.2 _ _ ((Fin.cast_lt_cast hr'.1.symm).mpr hij) _ (ht i y hy) _ (ht j x hx)
    simpa [mirror_apply] using hh

theorem pair (h : Past w) (hr : Reflected o w w') (hu : Past u) : Decreasing (w' ++ u) := by
  obtain ⟨hd,hs⟩ := reflected_dec h.1 hr
  refine ⟨List.forall_mem_append.mpr ⟨hd.1,hu.1.1⟩,
    List.pairwise_append.mpr ⟨hd.2,hu.1.2,?_⟩⟩
  intro e he f hf x hx y hy
  obtain ⟨g,hg,hm⟩ := hs e he
  have hp := h.2 g hg _ (hm _ hx)
  simp [mirror_apply] at hp
  exact lt_trans (hu.2 _ hf _ hy) hp

theorem translation (p : PeriodicLaws o d S) (q : PointLimit o G S) (a : Space)
    (hw : Timed w) : value G (move a w) = value G w := by
  refine tendsto_nhds_unique_of_eventuallyEq (q.limit _ (timed_move a hw)) (q.limit _ hw) ?_
  filter_upwards [separate p.periods hw] with i hi
  exact p.translation i a _ _ hi (moved a w)

/-- The imaginary parts of four quadratic forms determine the off-diagonal relation. -/
theorem polar {x y a b : ℂ} (h : ∀ z : ℂ,
    (a + z*x + (conj z*y + conj z*z*b)).im = 0) : y = conj x := by
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h I
  have h4 := h (-I)
  simp at h1 h2 h3 h4
  apply Complex.ext <;> simp <;> linarith

theorem real_period (p : PeriodicLaws o d S) (hr : Reflected o w w')
    (i : ℕ) (hi : Separate (d i) w ∧ ∀ e ∈ w, ∀ x ∈ tsupport e.2, -(d i / 2) < x 3 ∧ x 3 < 0) :
    S i w' = conj (S i w) := by
  apply polar (a := S i []) (b := S i (w' ++ w))
  intro z
  obtain ⟨r,_,he⟩ := p.positive i 2 ![1,z] ![[],w] ![[],w']
    (by
      intro j; fin_cases j
      · exact ⟨⟨1,one_pos,by simp [Apart]⟩,by simp⟩
      · exact hi)
    (by intro j; fin_cases j; exact .nil; exact hr)
  simpa [Fin.sum_univ_two] using congrArg Complex.im he

/-- Reflection holds in any order of disjoint time intervals. -/
theorem real_timed (p : PeriodicLaws o d S) (q : PointLimit o G S)
    (hw : Timed w) (hw' : Timed w') (hr : Reflected o w w') :
    value G w' = conj (value G w) := by
  obtain ⟨a,ha⟩ := past_move hw
  have hr' : Reflected o (move a w) (move (mirror 3 a) w') := by
    rw [Reflected,move,move,← List.map_reverse,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    refine List.Forall₂.imp (fun e f hef => ⟨hef.1,fun x => ?_⟩) hr
    simp only [shift_apply,flip_eq_mirror,← map_sub]
    simpa only [flip_eq_mirror] using hef.2 (x-a)
  rw [← translation p q a hw,← translation p q (mirror 3 a) hw']
  refine tendsto_nhds_unique_of_eventuallyEq (q.limit _ (timed_move _ hw'))
    (Complex.continuous_conj.continuousAt.tendsto.comp (q.limit _ (timed_move a hw))) ?_
  filter_upwards [half p.periods (timed_move a hw)] with i hi
  exact real_period p hr' i ⟨hi.1,fun e he x hx => ⟨hi.2 e he x hx,ha e he x hx⟩⟩

theorem positive (p : PeriodicLaws o d S) (q : PointLimit o G S)
    (n : ℕ) (c : Fin n → ℂ) (w w' : Fin n → Word V)
    (hw : ∀ i, Past (w i)) (hr : ∀ i, Reflected o (w i) (w' i)) :
    ∃ r : ℝ, 0 ≤ r ∧ form G c c w' w = r := by
  let F := fun i => ∑ k, ∑ l, conj (c k) * c l * S i (w' k ++ w l)
  have hl : Tendsto F atTop (𝓝 (form G c c w' w)) :=
    tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
      (q.limit _ (timed (pair (hw k) (hr k) (hw l)))).const_mul _
  have hp : ∀ᶠ i in atTop, 0 ≤ (F i).re ∧ (F i).im = 0 := by
    filter_upwards [eventually_all.mpr fun k => half p.periods (timed (hw k).1)] with i hi
    obtain ⟨r,h1,h2⟩ := p.positive i n c w w' (fun k => ⟨(hi k).1,
      fun e he x hx => ⟨(hi k).2 e he x hx,(hw k).2 e he x hx⟩⟩) hr
    change F i = _ at h2
    rw [h2]; exact ⟨h1,rfl⟩
  refine ⟨_,ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hl) (hp.mono fun _ h => h.1),?_⟩
  apply Complex.ext
  · rfl
  · exact tendsto_nhds_unique_of_eventuallyEq (continuous_im.continuousAt.tendsto.comp hl)
      tendsto_const_nhds (hp.mono fun _ h => h.2)

end Point
open Point

theorem valueNode : ValueNode := by
  intro V _ _ o G d S p q
  have lin (u u' : Word V) (z : ℂ) (v v' : V) (f : Test) (h : Decreasing (u ++ (v,f) :: u')) :
      value G (u ++ (z • v + v', f) :: u') =
        z * value G (u ++ (v,f) :: u') + value G (u ++ (v',f) :: u') := by
    refine tendsto_nhds_unique_of_eventuallyEq (q.limit _ (timed (label h _)))
      (((q.limit _ (timed h)).const_mul z).add (q.limit _ (timed (label h v')))) ?_
    filter_upwards [separate p.periods (timed h)] with i hi
    exact p.linear_label i _ _ _ _ _ _ hi
  refine ⟨?_,lin,?_,?_,positive p q,?_,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (q.limit [] (by simp [Timed]))
      tendsto_const_nhds (.of_forall p.empty)
  · intro u u' z v f g h h'
    have hl : tsupport ⇑(z • f + g) ⊆ tsupport f ∪ tsupport g :=
      (tsupport_add (fun x => z • f x) (⇑g)).trans
        (Set.union_subset_union (tsupport_smul_subset_right (fun _ => z) (⇑f)) Set.Subset.rfl)
    refine tendsto_nhds_unique_of_eventuallyEq (q.limit _ (timed (slot h h' hl)))
      (((q.limit _ (timed h)).const_mul z).add (q.limit _ (timed h'))) ?_
    filter_upwards [separate p.periods (timed h), separate p.periods (timed h')] with i hi hi'
    exact p.linear_test i _ _ _ _ _ _ hi hi'
  · intro a w w' hw hm
    rw [eq_move hm]
    exact translation p q a (timed hw)
  · intro w w' hw hr
    exact real_timed p q (timed hw) (timed (reflected_dec hw hr).1) hr
  · intro u u' v f h
    have hd := label h (o.star (o.star v) - v)
    have hz : value G (u ++ (o.star (o.star v) - v,f) :: u') = 0 := by
      refine tendsto_nhds_unique_of_eventuallyEq (q.limit _ (timed hd)) tendsto_const_nhds ?_
      filter_upwards [separate p.periods (timed hd)] with i hi
      exact p.star_star i v _ _ _ hi
    simpa only [hz,one_smul,sub_add_cancel,mul_zero,zero_add] using lin u u' 1 _ v f hd

end
end TargetReconstruction.Periodic
