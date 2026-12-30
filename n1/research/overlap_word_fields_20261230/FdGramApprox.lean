import FdGramFinite

/-!
# The residual is orthogonal to the finite span and has minimal norm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {I : Type} (E : I → H)

theorem gram_orthogonal {v : H} {s : Finset I} {c : s → ℂ}
    (h : Normal (fun i j => ⟪E i,E j⟫_ℂ) (fun i => ⟪E i,v⟫_ℂ) s c)
    {u : H} (m : u ∈ finiteWords E s) : ⟪u,v-combination E s c⟫_ℂ = 0 := by
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp m
  rw [sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_smul_left,inner_sub_right,combination_read,h i,sub_self,mul_zero]

theorem gram_best {v : H} {s : Finset I} {c : s → ℂ}
    (h : Normal (fun i j => ⟪E i,E j⟫_ℂ) (fun i => ⟪E i,v⟫_ℂ) s c)
    {u : H} (m : u ∈ finiteWords E s) :
    ‖v-combination E s c‖ ≤ ‖v-u‖ := by
  let y := combination E s c
  have p := gram_orthogonal E h ((finiteWords E s).sub_mem (combination_mem E s c) m)
  have a : ⟪v-u,v-y⟫_ℂ = ⟪v-y,v-y⟫_ℂ := by
    conv_lhs => lhs; rw [show v-u = (v-y) + (y-u) by abel]
    rw [inner_add_left,p,add_zero]
  rcases (norm_nonneg (v-y)).eq_or_lt with q|q
  · exact q.symm.le.trans (norm_nonneg _)
  · apply le_of_mul_le_mul_right _ q
    have b := norm_inner_le_norm (𝕜 := ℂ) (v-u) (v-y)
    rw [a] at b
    simpa [inner_self_eq_norm_sq_to_K,sq] using b

theorem gram_near (d : Dense (Submodule.span ℂ (Set.range E) : Set H))
    (v : H) {ε : ℝ} (h : 0 < ε) :
    ∃ s : Finset I, ∀ t : Finset I, s ⊆ t → ∀ c,
      Normal (fun i j => ⟪E i,E j⟫_ℂ) (fun i => ⟪E i,v⟫_ℂ) t c →
      ‖v-combination E t c‖ < ε := by
  obtain ⟨u,m,k⟩ := Metric.mem_closure_iff.mp (d v) ε h
  change u ∈ Submodule.span ℂ (Set.range E) at m
  rw [← Set.image_univ] at m
  obtain ⟨s,-,a,e⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp m
  have g : u ∈ finiteWords E s := (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨a,e⟩
  rw [dist_eq_norm] at k
  exact ⟨s,fun _ j _ r => (gram_best E r (finite_mono E j g)).trans_lt k⟩

#print axioms FieldReconstruction.gram_orthogonal
#print axioms FieldReconstruction.gram_best
#print axioms FieldReconstruction.gram_near
end FieldReconstruction
