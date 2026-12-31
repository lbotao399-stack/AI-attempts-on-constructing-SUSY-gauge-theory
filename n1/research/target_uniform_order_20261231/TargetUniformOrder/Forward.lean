import TargetUniformOrder.Packets
import TargetUniformOrder.TestBound
import TargetUniformOrder.Nested
import TargetUniformOrder.Readings

/-! Any original lattice limit supplies all finite stages on the same cutoff function. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {Q : Atlas} {B : Window → Budget} {R : ℕ → Regulator}

def atIndex (P : Path c N a β Z) (m n : ℕ) : Regulator :=
  ⟨N m n,a m n,β m n,Z m n,P.positive m n,P.blocks m n⟩

theorem Path.small (P : Path c N a β Z) (M : ℕ) :
    both (fun m n => UniformOrder.small (atIndex P m n) M) := by
  unfold both
  filter_upwards [P.period M] with m hm
  exact ((Metric.tendsto_nhds.mp (P.spacing m)) _ (by positivity : 0 < 1 / ((M:ℝ)+1))).and
    (((P.coupling m).eventually_ge_atTop _).and hm)

theorem CountableReads.budget (h : CountableReads Q G j c N a β Z)
    (P : Path c N a β Z) (w : Window) :
    ∃ b : Budget, both (fun m n => ∀ g ∈ panel (Q.compact w.1 w.2.2) b.order
      ((atIndex P m n).cost_nonneg c w.2.1), ‖(atIndex P m n).form c w.2.1 g‖ ≤ b.C) := by
  obtain ⟨C,t,hb⟩ := h.bound w.2.1 w.2.2
  refine ⟨⟨t,max C 0,le_max_right _ _⟩,?_⟩
  unfold both
  filter_upwards [hb] with m hm
  filter_upwards [hm] with n hn
  exact panel_test _ t _ (le_max_right C 0) _ fun f hf => (hn f hf).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _))

theorem CountableReads.feasible (h : CountableReads Q G j c N a β Z)
    (P : Path c N a β Z) : Feasible Q G j c := by
  choose B hb using h.budget P
  refine ⟨B,fun M => ?_⟩
  have hstage (u : ℕ) : both (fun m n => boundedAt Q c (atIndex P m n) B (windows u) ∧
      ∀ i ≤ M, accurate Q G j c (atIndex P m n) (windows u) M i) := by
    refine both.and (hb (windows u)) (both.prefix M (fun i => ?_))
    exact (h (windows u).1 (windows u).2.1 (windows u).2.2).2 i _ (by positivity)
  obtain ⟨m,n,hs⟩ := ((P.small M).and (both.prefix M hstage)).realized
  exact ⟨atIndex P m n,hs⟩

end
end TargetReconstruction.UniformOrder
