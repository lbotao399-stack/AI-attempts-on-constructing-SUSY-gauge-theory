import D4Bridge.GraphContinuity

/-! A countable closed linear cover of the diagonal of a continuous quadratic map has one member containing the full diagonal. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
theorem quadratic_cover [TopologicalSpace X] [BaireSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℂ X] [TopologicalSpace Y] {I : Type} [Countable I]
    (U : I → Submodule ℂ Y) (cl : ∀ i, IsClosed (U i : Set Y))
    (q : X → Y) (c : Continuous q)
    (hq : ∀ x a : X, ∀ t : ℂ, q (x + t • a) + q (x - t • a) - (q x + q x) =
      (2 * conj t * t) • q a)
    (hit : ∀ a, ∃ i, q a ∈ U i) : ∃ i, ∀ a, q a ∈ U i := by
  let K (i : I) := q ⁻¹' (U i : Set Y)
  have union : ⋃ i, K i = univ := by
    exact eq_univ_of_forall fun x => mem_iUnion.mpr (hit x)
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i => (cl i).preimage c) union
  have m : q x ∈ U i := show x ∈ K i from interior_subset hx
  have h : K i ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  refine ⟨i, fun a => ?_⟩
  have p : Tendsto (fun t : ℂ => x + t • a) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℂ => x + t • a) by fun_prop).continuousWithinAt
      (s := ({0} : Set ℂ)ᶜ) (x := 0) |>.tendsto
  have n : Tendsto (fun t : ℂ => x - t • a) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℂ => x - t • a) by fun_prop).continuousWithinAt
      (s := ({0} : Set ℂ)ᶜ) (x := 0) |>.tendsto
  obtain ⟨t,⟨ht,hu⟩,hz⟩ := ((p.eventually_mem h |>.and (n.eventually_mem h)).and
    (eventually_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ) (a := 0))).exists
  have nz : t ≠ 0 := hz
  have inside : q (x+t • a) + q (x-t • a) - (q x + q x) ∈ U i :=
    (U i).sub_mem ((U i).add_mem ht hu) ((U i).add_mem m m)
  rw [hq] at inside
  exact (U i).smul_mem_iff (show (2:ℂ) * conj t * t ≠ 0 by simp [nz]) |>.mp inside

#print axioms XuGap.NativeSchwartz.quadratic_cover
end XuGap.NativeSchwartz
