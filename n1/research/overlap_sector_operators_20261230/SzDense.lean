import VcEnd

/-!
# Extending weak convergence on a total family by a uniform norm bound
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory} {ι : Type} {F : Filter ι}

theorem extend_test (s : Seed T) {f : ι → T.H} {y : T.H}
    {C : ℝ} (c : ∀ i, ‖f i‖ ≤ C)
    (a : ∀ w ∈ T.localVectors, Tendsto (fun i => ⟪(w : T.H),f i⟫_ℂ) F (𝓝 ⟪(w : T.H),y⟫_ℂ))
    (v : T.H) : Tendsto (fun i => ⟪v,f i⟫_ℂ) F (𝓝 ⟪v,y⟫_ℂ) := by
  obtain ⟨u,b,h⟩ := mem_closure_iff_seq_limit.mp (s.total v)
  have p (n : ℕ) : Tendsto (fun i => ⟪u n,f i⟫_ℂ) F (𝓝 ⟪u n,y⟫_ℂ) := by
    obtain ⟨w,d,e⟩ := b n
    rw [← e]
    exact a _ d
  have k : Tendsto (fun n => ‖v-u n‖ * C) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using ((tendsto_const_nhds (x := v)).sub h).norm.mul_const C
  refine approximation p (h.inner tendsto_const_nhds) k ?_
  intro n i
  rw [← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (c i) (norm_nonneg _))

#print axioms SectorLimit.extend_test
end SectorLimit
