import XuGap.WardDeflatedLayers

/-!
# Count a newly selected slot with an arbitrary dependence on the old set
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

theorem move_slot (i : I) (g : Finset I → ℝ) :
    (∑ u : Finset I, if i ∉ u then item x u * x i * g u else 0) =
      ∑ u : Finset I, if i ∈ u then item x u * g (u.erase i) else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter]
  refine Finset.sum_bij' (fun u _ => insert i u) (fun v _ => v.erase i)
    (by intros; simp) (by intros; simp) ?_ ?_ ?_
  · intro u hu
    exact Finset.erase_insert ((Finset.mem_filter.mp hu).2)
  · intro v hv
    exact Finset.insert_erase ((Finset.mem_filter.mp hv).2)
  · intro u hu
    have hi := (Finset.mem_filter.mp hu).2
    rw [Finset.erase_insert hi,item,item,Finset.prod_insert hi,mul_comm _ (x i)]

theorem incidence (g : Finset I → I → ℝ) :
    (∑ u : Finset I, item x u * ∑ i ∈ uᶜ, x i * g u i) =
      ∑ u : Finset I, item x u * ∑ i ∈ u, g (u.erase i) i := by
  calc
    _ = ∑ i, ∑ u : Finset I, if i ∉ u then item x u * x i * g u i else 0 := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
      refine Finset.sum_congr rfl fun u _ => ?_
      have he : Finset.univ.filter (fun i => i ∉ u) = uᶜ := by ext; simp
      rw [← Finset.sum_filter,he,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = ∑ i, ∑ u : Finset I, if i ∈ u then item x u * g (u.erase i) i else 0 :=
      Finset.sum_congr rfl fun i _ => move_slot x i (fun u => g u i)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter,Finset.mul_sum]
      simp

#print axioms XuGap.WardDeflated.move_slot
#print axioms XuGap.WardDeflated.incidence

end XuGap.WardDeflated
