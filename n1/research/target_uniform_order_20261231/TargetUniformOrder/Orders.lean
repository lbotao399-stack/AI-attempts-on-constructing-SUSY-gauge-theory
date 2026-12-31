import TargetUniformOrder.Carrier

/-! Finite controlling families include all observed derivatives and one more derivative. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def extra (s : Orders) : Orders :=
  insert (0,0) (s.image (fun i => (0,i.2)) ∪ s.image (fun i => (0,i.2 + 1)))

theorem lower {s : Orders} {k n : ℕ} (h : (k,n) ∈ s) (f : TestSpace X) :
    SchwartzMap.seminorm ℂ k n f ≤ gauge s f :=
  Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ X ℂ) h) f

theorem gauge_mono {s t : Orders} (h : s ⊆ t) (f : TestSpace X) :
    gauge s f ≤ gauge t f :=
  Seminorm.le_def.mp (Finset.sup_mono h) f

theorem derivative_bound {s : Orders} {n : ℕ} (h : (0,n) ∈ s)
    (f : TestSpace X) (x : X) : ‖iteratedFDeriv ℝ n f x‖ ≤ gauge s f := by
  refine (le_trans ?_ (lower h f))
  simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm ℂ 0 n f x

theorem zero_of_gauge {s : Orders} (h : (0,0) ∈ s) (f : TestSpace X)
    (he : gauge s f = 0) : f = 0 := by
  ext1 x
  apply norm_le_zero_iff.mp
  exact (SchwartzMap.norm_le_seminorm ℂ f x).trans ((lower h f).trans he.le)

end
end TargetReconstruction.UniformOrder
