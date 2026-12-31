import TargetReconstruction.WardInputs.Nodes
import TargetReconstruction.Derivative.Tube

namespace TargetReconstruction.Ward.Real
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

/-- The labels for the summand in which the variation acts at position `i`. -/
def varied (o : Ops V) (D : V →ₗ[ℂ] V) (u : Fin k → V) (i n : Fin k) : V :=
  if n < i then o.par (u n) else if n = i then D (u n) else u n

/-- The recursive variation expands as a sum over the positions of the varied field. -/
theorem vary_sum (o : Ops V) (D : V →ₗ[ℂ] V) (u : Fin k → V) (f : Fin k → Test)
    (ψ : T.domain) :
    T.vary o D (List.ofFn fun j => (u j, f j)) ψ =
      ∑ i, T.word (List.ofFn fun j => (varied o D u i j, f j)) ψ := by
  induction k with
  | zero => simp [Theory.vary]
  | succ k ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, Theory.vary, ih, map_sum]
    simp [List.ofFn_succ, varied, Theory.word]

/-- A sum vanishing at ordered Euclidean points vanishes throughout the tube. -/
theorem tube_sum (W : Wightman o T) (C : Continues T G) (v : Fin k → Fin k → V)
    (h : ∀ y, Function.Injective y → ∑ i, G k y (v i) = 0) :
    ∀ z ∈ tube k, ∑ i, T.continued (v i) z = 0 := by
  have d : DifferentiableOn ℂ (fun z => ∑ i, T.continued (v i) z) (tube k) :=
    DifferentiableOn.fun_sum fun i _ => W.analytic (v i)
  have e := Deriv.direction_eq d d 0 ?_
  · intro z hz
    exact (e z hz).symm.trans (map_zero _)
  intro y hy
  have ht : StrictAnti (fun i => y i 3) := fun i j hij => hy i j hij
  have inj : Function.Injective y := fun _ _ eq => ht.injective (congrArg (fun x : Space => x 3) eq)
  simp only [map_zero, C k _ y hy, h y inj]

/-- Taking the boundary value of a zero sum gives a zero sum of vacuum expectations. -/
theorem boundary_sum (W : Wightman o T) (v : Fin k → Fin k → V) (f : Fin k → Test)
    (h : ∀ z ∈ tube k, ∑ i, T.continued (v i) z = 0) :
    ∑ i, ⟪T.vacuum, T.word (List.ofFn fun j => (v i j, f j)) ⟨T.vacuum, W.vacuum_mem⟩⟫_ℂ = 0 := by
  have lim := tendsto_finsetSum Finset.univ fun i _ => (W.boundary (v i) f).2
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have pos : 0 < ε := hε
  rw [← integral_finsetSum _ (fun i _ => (W.boundary (v i) f).1 ε pos)]
  simp only [← Finset.mul_sum, h _ (Wick.shifted_mem _ pos), mul_zero, integral_zero]

end
end TargetReconstruction.Ward.Real
