import TargetProductPeriods.Increments
import TargetProductPeriods.TwoScales

/-! Within one controlled period a change of test can be made uniformly small on the cutoff tail. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

theorem perturb {m n : ℕ} {B : ℝ} (h : Separated D)
    (hn : ∀ u : Factors k, InBox u D →
      ‖A m n (Boundary.tensor u)‖ ≤ B * ∏ i, gauge (s i) (u i)) (u v : Inputs D) :
    dist (rowSamples A m (vals u) n) (rowSamples A m (vals v) n) ≤ changeBound B s u v := by
  rw [dist_comm,dist_eq_norm,rowSamples,rowSamples,← map_sub,expansion,map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [map_smul,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact hn _ (face_inside h u v t)

theorem ProductTail.near {m : ℕ} (p : ProductTail A D s m) (h : Separated D)
    (u : Inputs D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 u, ∀ᶠ n in atTop,
      dist (rowSamples A m (vals u) n) (rowSamples A m (vals v) n) < ε := by
  obtain ⟨B,_,H⟩ := p
  have hl : changeBound B s u u < ε := by rwa [change_self]
  filter_upwards [(change_continuous B s u).continuousAt.eventually (gt_mem_nhds hl)] with v hv
  exact H.mono fun n hn => (perturb h hn u v).trans_lt hv

end
end TargetReconstruction.UniformOrder
