import VcMaxClaim

/-!
# Reduction by the orthogonal projection onto a closed invariant space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (K : Submodule ℂ H) [K.HasOrthogonalProjection]

def orth : H →L[ℂ] H := K.subtypeL.comp K.orthogonalProjection

omit [CompleteSpace H] in
theorem orth_mem (x : H) : orth K x ∈ K := (K.orthogonalProjection x).property

omit [CompleteSpace H] in
theorem orth_fixes {x : H} (p : x ∈ K) : orth K x = x :=
  Submodule.orthogonalProjection_eq_self_iff.mpr p

omit [CompleteSpace H] in
theorem orth_pair {v : H} (p : v ∈ K) (w : H) : ⟪v,orth K w⟫_ℂ = ⟪v,w⟫_ℂ :=
  K.inner_orthogonalProjection_eq_of_mem_left ⟨v,p⟩ w

theorem orth_star : (orth K).adjoint = orth K := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc
    _ = ⟪orth K y,orth K x⟫_ℂ := (orth_pair K (orth_mem K y) x).symm
    _ = _ := K.inner_orthogonalProjection_eq_of_mem_right (K.orthogonalProjection x) y

omit [CompleteSpace H] [K.HasOrthogonalProjection] in
theorem orth_eq {x y : H} (h : x ∈ K) (k : y ∈ K)
    (p : ∀ v ∈ K, ⟪v,x⟫_ℂ = ⟪v,y⟫_ℂ) : x = y := by
  have q := p (x-y) (K.sub_mem h k)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right,q,sub_self]

#print axioms InvariantClosure.orth
#print axioms InvariantClosure.orth_mem
#print axioms InvariantClosure.orth_fixes
#print axioms InvariantClosure.orth_pair
#print axioms InvariantClosure.orth_star
#print axioms InvariantClosure.orth_eq
end InvariantClosure
