import TargetProductPeriods.Modes
import TargetProductPeriods.ModeNorm

/-! Use actual convergence along the rows when passing subtraction through the inner limit. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {E : Type} [NormedAddCommGroup E]
  {F H : ℕ → ℕ → E → ℂ} {g h : E → ℂ}

theorem Modes.sub (a : Modes F g) (b : Modes H h) :
    Modes (fun m n ξ => F m n ξ - H m n ξ) (fun ξ => g ξ - h ξ) := by
  obtain ⟨A,p,hA,ha⟩ := a.bound
  obtain ⟨B,q,hB,hb⟩ := b.bound
  refine ⟨fun ξ => ?_,⟨A+B,max p q,add_nonneg hA hB,?_⟩,?_⟩
  · apply ((a.convergence ξ).sub (b.convergence ξ)).congr'
    filter_upwards [ha,hb] with m hm hn
    exact (((hm ξ).cap.1.sub (hn ξ).cap.1).limUnder_eq).symm
  · filter_upwards [ha,hb] with m hm hn
    exact fun ξ => sub_disk hA hB ξ (hm ξ) (hn ξ)
  obtain ⟨r,hr⟩ := a.rows
  obtain ⟨s,hs⟩ := b.rows
  refine ⟨max r s,?_⟩
  filter_upwards [hr,hs] with m hm hn
  obtain ⟨M,hM,h₁⟩ := hm
  obtain ⟨L,hL,h₂⟩ := hn
  refine ⟨M+L,add_nonneg hM hL,?_⟩
  filter_upwards [h₁,h₂] with n fn gn
  exact fun ξ => sub_weight hM hL ξ (fn ξ) (gn ξ)

end
end TargetReconstruction.UniformOrder
