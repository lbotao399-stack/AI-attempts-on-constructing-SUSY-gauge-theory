import TargetUniformOrder.Ball
import TargetUniformOrder.Cutoff
import TargetUniformOrder.Scale
import TargetUniformOrder.Lower

/-! Exact criterion for bounds on two nested tails. No uniform bound on period constants is required. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {A : ArrayForm X} {K : Set X} {s : Orders} {m : ℕ}

variable [FiniteDimensional ℝ X]

theorem uniform (hK : IsCompact K) (hp : PointBounds A K) (hs : CommonOrder A K) :
    UniformBound A K := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,r,D,hr,_,ht⟩ := fixed_ball hK.isClosed hp s
  let u := t ∪ extra s
  let δ := min (r/2) 1
  have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  let T := {f ∈ testsOn K | gauge u f ≤ δ}
  have hT : T ⊆ testsOn K := fun _ hf => hf.1
  have hT' : ∀ f ∈ T, gauge (extra s) f ≤ 1 := fun f hf =>
    (gauge_mono (Finset.subset_union_right (s₁ := t) (s₂ := extra s)) f).trans
      (hf.2.trans (min_le_right _ _))
  have hu : (0,0) ∈ u := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  refine ⟨(1+D)/δ,u,?_⟩
  filter_upwards [hs,ht] with m hm htm
  have he := simultaneous hK hm T hT hT' (D := D) fun f hf =>
    htm hm f hf.1 (lt_of_le_of_lt ((gauge_mono (Finset.subset_union_left) f).trans hf.2) hδr)
  filter_upwards [he] with n hn
  exact rescale hK.isClosed hu hδ (A m n) (fun f hf h => hn f ⟨hf,h⟩)

theorem uniform_iff (hK : IsCompact K) :
    UniformBound A K ↔ PointBounds A K ∧ CommonOrder A K :=
  ⟨fun h => ⟨h.point,h.common⟩,fun h => uniform hK h.1 h.2⟩

end
end TargetReconstruction.UniformOrder
