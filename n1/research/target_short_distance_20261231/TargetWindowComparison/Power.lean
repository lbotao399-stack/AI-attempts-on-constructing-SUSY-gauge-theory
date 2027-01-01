import TargetWindowComparison.Read
import TargetWindowComparison.Star

/-! Only finite-lattice readings of the original word and its prescribed reflection are needed. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {o' : Ops Label} {s : Scales} {R : ℝ} {w : ℕ → Word Label} {y : ℂ}
    {T : Sequence}

theorem lift_twice (L : TargetLabels o o' j) (d : ℝ) (x : Word Label) :
    liftWord j (twice o' d x) = twice o d (liftWord j x) := by
  simp only [twice,liftWord,List.map_append,List.map_reverse,List.map_map]
  congr 3
  funext e
  simp only [Function.comp_apply,turn,shift,L.star]

theorem lift_slab (j : Label →ₗ[ℂ] V) {x : Word Label} (h : Slab R x) :
    Slab R (liftWord j x) := by
  refine ⟨⟨?_,List.pairwise_map.mpr h.ordered.2⟩,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact h.ordered.1 _ ha
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact h.bound _ ha

/-- The outer variable is a test scale in the first line and a pair
(distance, test scale) in the second line. The inner pair is always
(period, cutoff), in that order. -/
structure FiniteTests (T : Sequence) (o' : Ops Label) (s : Scales) (R : ℝ)
    (w : ℕ → Word Label) (y : ℂ) : Prop where
  mean : Reads T atTop w y
  square : Reads T stages (fun i : ℕ × ℕ => echo o' s R w i.1 i.2) (conj y * y)

theorem FiniteTests.settles (h : FiniteTests T o' s R w y)
    (A : T.converges G j) (E : Away G) (L : TargetLabels o o' j)
    (b : ∀ n, Slab (R * s.r n) (w n)) :
    Settles o G (fun n => liftWord j (w n)) y := by
  refine settle_stages (s := s) (R := R) (fun n => lift_slab j (b n))
    (h.mean.limit A E fun n => (b n).ordered) ?_
  have q (i : ℕ × ℕ) : Decreasing (echo o' s R w i.1 i.2) :=
    echo_order (b i.2) (gap_gt s R i.1 i.2)
  refine (h.square.limit A E q).congr ?_
  intro i
  rw [echo,lift_twice L]
  rfl

end
end TargetReconstruction.ShortTest
