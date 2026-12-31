import TargetReconstruction.AverageInputs.SquarePoints

namespace TargetReconstruction.Average.Square
open Paper Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {n : ℕ}

omit [AddCommGroup V] [Module ℂ V] in
/-- A list of length n can be indexed by the standard finite set. -/
theorem indexed (w : Word V) (h : w.length = n) :
    ∃ a : Fin n → V × Test, w = List.ofFn a := by
  subst n
  exact ⟨w.get, (List.ofFn_get w).symm⟩

/-- The shifted reflection determines the labels and the conjugate test functions. -/
def Matched (o : Ops V) (t : ℝ) (a b : Fin n → V × Test) : Prop :=
  ∀ i, (b i).1 = o.star (a i.rev).1 ∧ ∀ x, (b i).2 (mirror t x) = conj ((a i.rev).2 x)

/-- Extract the reflected array with the order reversed. -/
theorem matched_of_lists {a b c : Fin n → V × Test} {t : ℝ}
    (hr : Reflected o (List.ofFn a) (List.ofFn c))
    (he : Earlier t (List.ofFn c) (List.ofFn b)) : Matched o t a b := by
  intro i
  have hc := (List.forall₂_iff_get.mp hr).2 i.rev.val
    (by simpa only [List.length_ofFn] using i.rev.isLt)
    (by simpa only [List.length_reverse, List.length_ofFn] using i.rev.isLt)
  have hb := (List.forall₂_iff_get.mp he).2 i.val (by simp) (by simp)
  simp only [List.get_eq_getElem, List.getElem_reverse, List.getElem_ofFn] at hc hb
  have e : (⟨(List.ofFn c).length - 1 - i.rev.val, by simp [Fin.val_rev]; omega⟩ : Fin n) = i :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  rw [e] at hc
  exact ⟨hb.1.trans hc.1, fun x => (hb.2 (TargetReconstruction.flip x)).trans (hc.2 x)⟩

/-- Doubled words admit matching arrays indexed by the same finite set. -/
theorem arrays {w m : Word V} (h : Doubled o w m) :
    ∃ (k : ℕ) (a b : Fin k → V × Test) (t : ℝ), w = List.ofFn a ∧
      m = List.ofFn b ++ List.ofFn a ∧ Matched o t a b ∧ Decreasing m := by
  obtain ⟨w', u, t, hr, he, rfl, hd⟩ := h
  have h₁ : w'.length = w.length := by simpa using (List.forall₂_iff_get.mp hr).1.symm
  have h₂ : u.length = w.length := (List.forall₂_iff_get.mp he).1.symm.trans h₁
  obtain ⟨a, ha⟩ := indexed w (n := w.length) rfl
  obtain ⟨c, hc⟩ := indexed w' h₁
  obtain ⟨b, hb⟩ := indexed u h₂
  refine ⟨_, a, b, t, ha, congrArg₂ List.append hb ha, ?_, hd⟩
  apply matched_of_lists (c := c)
  · rwa [← ha, ← hc]
  · rwa [← hb, ← hc]

variable {a b : Fin n → V × Test} {t : ℝ}

/-- The affine reflection maps the closed supports to the corresponding closed supports. -/
theorem mirror_mem (h : Matched o t a b) (i : Fin n) (x : Space)
    (hx : x ∈ tsupport (a i.rev).2) : mirror t x ∈ tsupport (b i).2 := by
  have c : Continuous (mirror t) := by unfold mirror TargetReconstruction.flip; fun_prop
  refine closure_minimal (s := Function.support (a i.rev).2) ?_
    ((isClosed_tsupport (b i).2).preimage c) hx
  intro y hy
  apply subset_tsupport
  rw [Function.mem_support, (h i).2]
  exact fun he => hy ((starRingEnd ℂ).injective (he.trans (map_zero _).symm))

/-- The Cartesian product of the closed supports of the test functions. -/
def box (a : Fin n → V × Test) := Set.univ.pi fun i => tsupport (a i).2

/-- Each point of the word is earlier than its own mirror. -/
theorem box_below (h : Matched o t a b) (d : Decreasing (List.ofFn b ++ List.ofFn a)) :
    box a ⊆ below t n := by
  obtain ⟨_, ha, cross⟩ := List.pairwise_append.mp d.2
  intro y hy
  have m (i : Fin n) := hy i (Set.mem_univ i)
  refine ⟨fun i j ij => List.pairwise_ofFn.mp ha ij _ (m i) _ (m j), fun i => ?_⟩
  have hx := mirror_mem h i.rev (y i) (by simpa using m i)
  have l := cross (b i.rev) (List.mem_ofFn.mpr ⟨_, rfl⟩) (a i) (List.mem_ofFn.mpr ⟨_, rfl⟩)
    _ hx _ (m i)
  simp [mirror, TargetReconstruction.flip] at l
  linarith

omit [AddCommGroup V] [Module ℂ V] in
/-- Decreasing words have a compact product of closed supports. -/
theorem compact_box (d : Decreasing (List.ofFn b ++ List.ofFn a)) : IsCompact (box a) :=
  isCompact_univ_pi fun i => d.1 (a i) (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

/-- The scalar coefficient of a point vector. -/
def weight (a : Fin n → V × Test) (x : Fin n → Space) : ℂ := ∏ i, (a i).2 (x i)

omit [AddCommGroup V] [Module ℂ V] in
/-- A nonzero coefficient forces every point into the corresponding support. -/
theorem mem_box {x : Fin n → Space} (h : weight a x ≠ 0) : x ∈ box a := by
  intro i _
  apply subset_tsupport
  intro hi
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) hi)

omit [AddCommGroup V] [Module ℂ V] in
/-- Multiplication by the tests gives a Bochner integrable vector field. -/
theorem integrable_weight {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {F : (Fin n → Space) → H} (h : IsCompact (box a)) (hc : ContinuousOn F (box a)) :
    Integrable fun x => weight a x • F x := by
  have s : Function.support (fun x => weight a x • F x) ⊆ box a := fun x hx =>
    mem_box fun he => hx (by simp [he])
  have c : Continuous (weight a) :=
    continuous_finsetProd _ fun i _ => (a i).2.continuous.comp (continuous_apply i)
  exact (integrableOn_iff_integrable_of_support_subset s).mp
    ((c.continuousOn.smul hc).integrableOn_compact h)

/-- The doubled coefficient factors into the conjugate and ordinary coefficients. -/
theorem weight_joint (h : Matched o t a b) (x y : Fin n → Space) :
    weight (Fin.append b a) (joint t x y) = conj (weight a x) * weight a y := by
  unfold weight joint
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, (h _).2, map_prod]
  exact congrArg (· * ∏ i, (a i).2 (y i)) (Equiv.prod_comp Fin.revPerm fun i => conj ((a i).2 (x i)))

/-- The labels on the first half are adjoints in reverse order. -/
theorem labels_joint (h : Matched o t a b) :
    (fun i => (Fin.append b a i).1) = Fin.append (fun i => o.star (a i.rev).1) (fun i => (a i).1) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, (h j).1]
  · simp only [Fin.append_right]

end
end TargetReconstruction.Average.Square
