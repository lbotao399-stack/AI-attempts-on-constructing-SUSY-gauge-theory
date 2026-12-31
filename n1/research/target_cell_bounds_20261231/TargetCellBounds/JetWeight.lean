import TargetCellBounds.TestShift

/-! Derivative seminorms without position weights are unchanged by arbitrary independent translations. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

def jets (s : Orders) (f : TestSpace Space) := gauge (s.image (fun i => (0,i.2))) f

theorem jets_nonneg (s : Orders) (f : TestSpace Space) : 0 ≤ jets s f :=
  apply_nonneg _ _

theorem jet_shift_le (s : Orders) (f : TestSpace Space) (a : Space) :
    jets s (SchwartzMap.compSubConstCLM ℂ a f) ≤ jets s f := by
  refine Seminorm.finset_sup_apply_le (jets_nonneg s f) fun i hi => ?_
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  refine SchwartzMap.seminorm_le_bound ℂ 0 j.2 _ (jets_nonneg s f) fun x => ?_
  change ‖x‖^0 * ‖iteratedFDeriv ℝ j.2 (fun y => f (y-a)) x‖ ≤ _
  rw [pow_zero,one_mul,iteratedFDeriv_comp_sub]
  exact derivative_bound (Finset.mem_image_of_mem (fun i : ℕ × ℕ => (0,i.2)) hj) f (x-a)

theorem jet_shift (s : Orders) (f : TestSpace Space) (a : Space) :
    jets s (SchwartzMap.compSubConstCLM ℂ a f) = jets s f := by
  refine le_antisymm (jet_shift_le s f a) ?_
  have h := jet_shift_le s (SchwartzMap.compSubConstCLM ℂ a f) (-a)
  simpa only [SchwartzMap.compSubConstCLM_comp,add_neg_cancel,SchwartzMap.compSubConstCLM_zero,
    ContinuousLinearMap.id_apply] using h

theorem gauge_local {D : Set Space} {R : ℝ} (h₁ : 1 ≤ R)
    (hR : ∀ x ∈ D, ‖x‖ ≤ R) (s : Orders) {f : TestSpace Space} (hf : f ∈ testsOn D) :
    gauge s f ≤ R^(s.sup Prod.fst) * jets s f := by
  have hr : 0 ≤ R := zero_le_one.trans h₁
  have hp := jets_nonneg s f
  refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
  exact seminorm_le_of_support h₁ hR f hf (Finset.le_sup (f := Prod.fst) hi) hp
    fun x _ => derivative_bound (Finset.mem_image_of_mem (fun j : ℕ × ℕ => (0,j.2)) hi) f x

end
end TargetReconstruction.Cells
