import TargetBareSeeds.Uniform

/-! The estimates below concern one fixed finite list at a time. The starting cutoff may depend on the list. -/

namespace TargetBareSeeds
noncomputable section
open Filter Topology
variable {x y z w : ℕ → ℂ}

theorem bounded.zero : bounded 0 :=
  ⟨0, Eventually.of_forall (fun _ => by simp)⟩

theorem bounded.add (hx : bounded x) (hy : bounded y) : bounded (x + y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with n hn kn
  exact (norm_add_le (x n) (y n)).trans (add_le_add hn kn)

theorem close.refl (x : ℕ → ℂ) : close x x := by
  simp only [close, sub_self, tendsto_const_nhds]

theorem close.eq (h : ∀ n, x n = y n) : close x y := funext h ▸ close.refl x

theorem close.symm (h : close x y) : close y x := by
  simpa only [close,neg_sub,neg_zero] using (show Tendsto (fun n => x n-y n) atTop (𝓝 0) from h).neg

theorem close.trans (h : close x y) (k : close y z) : close x z := by
  unfold close at *
  simpa only [sub_add_sub_cancel,add_zero] using h.add k

theorem close.add (h : close x y) (k : close z w) : close (x + z) (y + w) := by
  unfold close at *
  simpa only [Pi.add_apply,sub_add_sub_comm,add_zero] using h.add k

theorem close.bound (h : close x y) (b : bounded y) : bounded x := by
  have e : bounded (x-y) := (show Tendsto (fun n => x n-y n) atTop (𝓝 0) from h).norm.isBoundedUnder_le
  simpa using e.add b

theorem close.limit (h : close x y) {a : ℂ} (b : Tendsto y atTop (𝓝 a)) :
    Tendsto x atTop (𝓝 a) := by
  unfold close at h
  simpa only [sub_add_cancel,zero_add] using h.add b

theorem close.sum {A : Type*} (l : List A) (f g : A → ℕ → ℂ)
    (h : ∀ a ∈ l, close (f a) (g a)) :
    close (fun n => (l.map fun a => f a n).sum) (fun n => (l.map fun a => g a n).sum) := by
  induction l with
  | nil => exact close.refl _
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a List.mem_cons_self).add (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem bounded.sum {A : Type*} (l : List A) (f : A → ℕ → ℂ)
    (h : ∀ a ∈ l, bounded (f a)) :
    bounded (fun n => (l.map fun a => f a n).sum) := by
  induction l with
  | nil => exact bounded.zero
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a List.mem_cons_self).add (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

end
end TargetBareSeeds

#print axioms TargetBareSeeds.bounded.zero
#print axioms TargetBareSeeds.bounded.add
#print axioms TargetBareSeeds.close.refl
#print axioms TargetBareSeeds.close.eq
#print axioms TargetBareSeeds.close.symm
#print axioms TargetBareSeeds.close.trans
#print axioms TargetBareSeeds.close.add
#print axioms TargetBareSeeds.close.bound
#print axioms TargetBareSeeds.close.limit
#print axioms TargetBareSeeds.close.sum
#print axioms TargetBareSeeds.bounded.sum
