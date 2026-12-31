import SectorGap.Mesh

/-!
# Finite sets with no rate of refinement

The right endpoints suffice even when the target is the last
endpoint. The first endpoint is never used.
-/

noncomputable section
open Filter Topology Set
namespace SectorGap.EnergyGrid

variable {l r x : ℝ}

theorem right_in (h : l < r) {N k : ℕ} (hk : k ≤ N) :
    node l r N (k+1) ∈ Ioc l r := by
  obtain ⟨a,b,c⟩ := cell h hk
  exact ⟨a.trans_lt b,c⟩

theorem last_node (l r : ℝ) (N : ℕ) : node l r N (N+1) = r := by
  rw [node,Nat.cast_add,Nat.cast_one,end_width,add_sub_cancel]

theorem right_follow (hx : x ∈ Ioc l r) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    ∃ k : ℕ → ℕ, (∀ N, k N ≤ m N) ∧
      Tendsto (fun N => node l r (m N) (k N + 1)) atTop (𝓝 x) := by
  rcases hx.2.eq_or_lt with e|b
  · subst x
    exact ⟨m,fun _ => le_rfl,by simpa only [last_node] using
      (tendsto_const_nhds (x := r) (f := (atTop : Filter ℕ)))⟩
  obtain ⟨k,t,u⟩ := follow (l := l) (r := r) (x := x) ⟨hx.1,b⟩
  refine ⟨k ∘ m,fun N => t _,?_⟩
  simp only [Function.comp_apply,next_node]
  simpa only [add_zero,Function.comp_def] using (u.add (width_zero l r)).comp hm

end SectorGap.EnergyGrid

#print axioms SectorGap.EnergyGrid.right_in
#print axioms SectorGap.EnergyGrid.last_node
#print axioms SectorGap.EnergyGrid.right_follow
