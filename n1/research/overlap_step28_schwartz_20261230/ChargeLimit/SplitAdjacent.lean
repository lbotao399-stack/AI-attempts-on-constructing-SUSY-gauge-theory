import ChargeLimit.AdjacentPositions
import ChargeLimit.SchemeChecks

/-! Expose an arbitrary adjacent pair in a tuple as consecutive
letters with fixed spectators. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Rotation
open Ordered Reconstruction Physical Tubes
variable {k : ℕ} {i j : Fin k}

lemma split_adjacent (hij : i.val+1=j.val) (w : Fin k → Paper.Field × Test) :
    ∃ u v : Word, List.ofFn w = u ++ w i :: w j :: v ∧
      List.ofFn (w ∘ Equiv.swap i j) = u ++ w j :: w i :: v := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      cases k with
      | zero => omega
      | succ k =>
        have hj : j = 1 := Fin.ext (by simpa using hij.symm)
        subst j
        let t := vecTail (vecTail w)
        have he : w = vecCons (w 0) (vecCons (w 1) t) := by
          change w = vecCons (vecHead w) (vecCons (vecHead (vecTail w)) (vecTail (vecTail w)))
          rw [cons_head_tail,cons_head_tail]
        refine ⟨[],List.ofFn t,?_,?_⟩
        · conv_lhs => rw [he]
          simp [List.ofFn_succ]
        conv_lhs => rw [he,cons_cons_comp_swap_zero_one]
        simp [List.ofFn_succ]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        obtain ⟨u,v,h1,h2⟩ := ih (i:=i) (j:=j) (by simpa using hij) (vecTail w)
        refine ⟨w 0::u,v,?_,?_⟩
        · rw [List.ofFn_succ]
          exact congrArg (w 0 :: ·) h1
        conv_lhs => rw [← cons_head_tail w,← cons_swap,List.ofFn_succ]
        simp only [cons_val_zero,cons_val_succ,List.cons_append]
        exact congrArg (w 0 :: ·) h2

lemma exchange_tuple {m : Word → ℂ} (h : Exchange m) (hij : i.val+1=j.val)
    (l : Fin k → Paper.Field) (f : Fin k → Test) (hc : ∀ a, HasCompactSupport (⇑(f a)))
    (hs : Spacelike (f i) (f j)) :
    m (tuple l f) = phase (l i) (l j) * m (tuple (l ∘ Equiv.swap i j) (f ∘ Equiv.swap i j)) := by
  let w := fun a => (l a,f a)
  obtain ⟨u,v,h1,h2⟩ := split_adjacent hij w
  have ht : CompactWord (u ++ w i :: w j :: v) := by
    rw [← h1]
    intro e he
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp he
    exact hc a
  have hu : CompactWord u := fun a ha => ht _ (List.mem_append_left _ ha)
  have hv : CompactWord v := fun a ha => ht _ (List.mem_append_right _ (by simp [ha]))
  change m (List.ofFn w) = _ * m (List.ofFn (w ∘ Equiv.swap i j))
  rw [h1,h2]
  exact h u v hu hv _ _ _ _ (hc i) (hc j) hs

end ChargeLimit.Rotation
