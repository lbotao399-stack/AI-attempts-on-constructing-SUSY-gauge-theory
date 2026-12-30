import FdGramApprox

/-!
# Cofinal scalar tests compute the exact inner product
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem gram_limit : GramLimitClaim := by
  intro H _ _ I E d v w ε h
  have a : ContinuousAt (fun x : H => ⟪w,x⟫_ℂ) v := by fun_prop
  obtain ⟨δ,p,j⟩ := Metric.continuousAt_iff.mp a ε h
  obtain ⟨s,g⟩ := gram_near E d v p
  refine ⟨s,fun t k => ⟨normal_exists E v t,fun c r => ?_⟩⟩
  rw [← combination_read,← dist_eq_norm]
  exact j (by rw [dist_comm,dist_eq_norm]; exact g t k c r)

theorem gram_contract : GramClaim := by
  classical
  intro H _ _ I E d v w z
  constructor
  · intro a
    by_contra p
    have h := dist_pos.mpr p
    obtain ⟨s,g⟩ := gram_limit E d v w (dist z ⟪w,v⟫_ℂ / 2) (half_pos h)
    obtain ⟨t,k,c,r,b⟩ := a _ (half_pos h) s
    have q := (g t k).2 c r
    let x := ∑ i : t, c i * ⟪w,E i⟫_ℂ
    have j := dist_triangle z x ⟪w,v⟫_ℂ
    rw [dist_comm z x,dist_eq_norm x z,dist_eq_norm x ⟪w,v⟫_ℂ] at j
    exact (lt_irrefl _ ((j.trans_lt (add_lt_add b q)).trans_eq (add_halves _)))
  · rintro rfl ε h s
    obtain ⟨t,g⟩ := gram_limit E d v w ε h
    obtain ⟨a,k⟩ := g (s ∪ t) Finset.subset_union_right
    obtain ⟨c,r⟩ := a
    exact ⟨s ∪ t,Finset.subset_union_left,c,r,k c r⟩

#print axioms FieldReconstruction.gram_limit
#print axioms FieldReconstruction.gram_contract
end FieldReconstruction
