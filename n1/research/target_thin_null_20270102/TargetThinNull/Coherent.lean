import TargetThinNull.Lift

/-! Choose the graph lift once for all error tolerances and all directions. This is operator norm convergence in the original full space. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H K : Submodule ℂ E} {Y : ℕ → Submodule ℂ E}

theorem coherent [FiniteDimensional ℂ E] (test : directions H Y)
    (dim : ∀ᶠ q in atTop, Module.finrank ℂ H ≤ Module.finrank ℂ (Y q))
    (h : IsCompl H K) :
    ∃ J : ℕ → H →L[ℂ] E, (∀ q, ∀ x : H, J q x ∈ Y q) ∧
      (∀ᶠ q in atTop, ∀ x : H, H.projectionOnto K h (J q x) = x) ∧
      Tendsto J atTop (𝓝 H.subtypeL) := by
  have a := TargetThinNull.lift test dim h zero_lt_one
  obtain ⟨n,u⟩ := eventually_atTop.1 a
  have b : ∀ q, ∃ A : H →L[ℂ] E, (∀ x : H, A x ∈ Y q) ∧
      (n ≤ q → ∀ x : H, H.projectionOnto K h (A x) = x) := by
    intro q
    by_cases g : n ≤ q
    · obtain ⟨r,k⟩ := u q g
      exact ⟨((Y q).subtype.comp r.toLinearMap).toContinuousLinearMap,
        fun x => (r x).2,fun _ x => (k x).1⟩
    · exact ⟨0,fun _ => (Y q).zero_mem,fun l => (g l).elim⟩
  choose J m p using b
  refine ⟨J,m,(eventually_ge_atTop n).mono p,?_⟩
  refine (Metric.tendsto_nhds (u := J) (a := H.subtypeL)).2 ?_
  intro ε he
  filter_upwards [TargetThinNull.lift test dim h (half_pos he),
    eventually_ge_atTop n] with q k g
  obtain ⟨r,s⟩ := k
  rw [dist_eq_norm (J q) H.subtypeL]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply ContinuousLinearMap.opNorm_le_bound _ (half_pos he).le
  intro x
  obtain ⟨y,hy⟩ := r.surjective ⟨J q x,m q x⟩
  have eq := (s y).1
  rw [hy] at eq
  have yx : y = x := eq.symm.trans (p q g x)
  rw [yx] at hy
  have val : J q x = (r x : E) := congrArg Subtype.val hy.symm
  change ‖J q x - (x : E)‖ ≤ _
  rw [val]
  exact (s x).2

end
end TargetThinNull

#print axioms TargetThinNull.coherent
