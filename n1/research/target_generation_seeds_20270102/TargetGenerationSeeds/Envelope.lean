import TargetGenerationSeeds.Null

/-! The space of jets modulo errors in every disjoint slot is stable under arbitrary further derivatives, without any growth condition on their order. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetGenerationWords TargetBareDifferences
open scoped SchwartzMap ContDiff
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}
    {D' : Fin 4 → V →ₗ[ℂ] V} {A : ℕ → Set V} {x y : V}
def reach (a : Words.SmearedLaws W) (D' : Fin 4 → V →ₗ[ℂ] V)
    (A : ℕ → Set V) := jetSpan D' A ⊔ invisible a

theorem reachable (a : Words.SmearedLaws W) :
    x ∈ reach a D' A ↔ ∃ y ∈ jetSpan D' A, NullOn W ⊤ (x-y) := by
  rw [reach,Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨y,hy,by rw [add_sub_cancel_left];exact hz⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,x-y,h,add_sub_cancel _ _⟩

theorem exchange (a : Words.SmearedLaws W) (e : x-y ∈ invisible a)
    (h : y ∈ reach a D' A) : x ∈ reach a D' A := by
  have z : x-y ∈ reach a D' A := (le_sup_right : invisible a ≤ reach a D' A) e
  simpa using (reach a D' A).add_mem z h

theorem listed (a : Words.SmearedLaws W) (D' : Fin 4 → V →ₗ[ℂ] V)
    {k : ℕ} (h : x ∈ A k) : x ∈ reach a D' A := by
  apply (le_sup_left : jetSpan D' A ≤ reach a D' A)
  exact Submodule.subset_span ⟨k,x,h,[],rfl⟩

theorem more {i : Fin 4} (h : x ∈ jetSpan D' A) : D' i x ∈ jetSpan D' A := by
  induction h using Submodule.span_induction with
  | mem y e =>
    obtain ⟨k,z,hz,r,rfl⟩ := e
    exact Submodule.subset_span ⟨k,z,hz,i :: r,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ g f => rw [map_add]; exact (jetSpan D' A).add_mem g f
  | smul r _ _ g => rw [map_smul]; exact (jetSpan D' A).smul_mem r g

theorem derivative (a : Words.SmearedLaws W) (m : moves W D')
    (h : x ∈ reach a D' A) (i : Fin 4) : D' i x ∈ reach a D' A := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  exact Submodule.mem_sup.mpr ⟨_,more (i := i) hy,_,null_derivative a m hz i,(map_add _ _ _).symm⟩

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.reach
#print axioms TargetGenerationSeeds.reachable
#print axioms TargetGenerationSeeds.exchange
#print axioms TargetGenerationSeeds.listed
#print axioms TargetGenerationSeeds.more
#print axioms TargetGenerationSeeds.derivative
