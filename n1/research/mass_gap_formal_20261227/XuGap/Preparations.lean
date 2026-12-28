import XuGap.ContinuumDomain

/-!
# Local bounded preparations are total in the vacuum representation

Approximate a word from the outside by a bounded local replacement
acting on its exact suffix. The suffix can then be approximated in
Hilbert norm, with the bounded replacement held fixed.
-/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {R : UnitResolution H} (F : ContinuumFields R ι)

def ContinuumFields.boundedPool : Set (H →L[ℂ] H) :=
  {B | ∃ K : Set Momentum, IsCompact K ∧ B ∈ F.observations K}

theorem ContinuumFields.pool_one : 1 ∈ F.boundedPool :=
  ⟨∅,isCompact_empty,fun _ _ _ => rfl⟩

theorem ContinuumFields.pool_mul {A B : H →L[ℂ] H}
    (ha : A ∈ F.boundedPool) (hb : B ∈ F.boundedPool) : A * B ∈ F.boundedPool := by
  obtain ⟨K,hk,h⟩ := ha
  obtain ⟨L,hl,k⟩ := hb
  exact ⟨K ∪ L,hk.union hl,Observed.mul (F.isotony subset_union_left h)
    (F.isotony subset_union_right k)⟩

def ContinuumFields.preparedStates : Submodule ℂ H where
  carrier := (fun W : H →L[ℂ] H => W F.vacuum) '' F.boundedPool
  zero_mem' := ⟨0,⟨∅,isCompact_empty,fun U _ _ => (map_zero U).symm⟩,rfl⟩
  add_mem' := by
    rintro _ _ ⟨A,⟨K,hk,h⟩,rfl⟩ ⟨B,⟨L,hl,k⟩,rfl⟩
    refine ⟨A+B,⟨K ∪ L,hk.union hl,?_⟩,rfl⟩
    intro U hu v
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,map_add,
      F.isotony subset_union_left h U hu,F.isotony subset_union_right k U hu]
  smul_mem' := by
    rintro z _ ⟨A,⟨K,hk,h⟩,rfl⟩
    refine ⟨z • A,⟨K,hk,?_⟩,rfl⟩
    intro U hu v
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,h U hu]

theorem ContinuumFields.pool_stable {A : H →L[ℂ] H} (ha : A ∈ F.boundedPool) :
    MapsTo A (F.preparedStates.topologicalClosure : Set H)
      (F.preparedStates.topologicalClosure : Set H) := by
  apply Set.MapsTo.closure _ A.continuous
  rintro _ ⟨B,hb,rfl⟩
  exact ⟨A * B,F.pool_mul ha hb,rfl⟩

theorem ContinuumFields.prepare_word (l : List (F.fields univ)) :
    (F.word l : H) ∈ F.preparedStates.topologicalClosure := by
  induction l with
  | nil => exact F.preparedStates.le_topologicalClosure ⟨1,F.pool_one,rfl⟩
  | cons A l ih =>
    obtain ⟨A,i,f,hf,_,rfl⟩ := A
    let v := F.word l
    change ((F.smear i f).act v : H) ∈ F.preparedStates.topologicalClosure
    have hc := F.preparedStates.isClosed_topologicalClosure
    apply hc.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨B,hb,h,_,_⟩ := F.approx_local i f hf (Subset.refl _) v v (half_pos hε)
    exact ⟨B v,F.pool_stable ⟨tsupport f,hf,hb⟩ ih, by
      rw [dist_eq_norm]
      exact h.trans_lt (half_lt_self hε)⟩

theorem ContinuumFields.pool_dense (h : F.cyclic) :
    Dense ((fun W : H →L[ℂ] H => W F.vacuum) '' F.boundedPool) := by
  apply Dense.of_closure
  apply (F.cyclic_hilbert h).mono
  change F.generated.map R.smooth.subtype ≤ F.preparedStates.topologicalClosure
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact F.prepare_word l

#print axioms XuGap.ContinuumFields.pool_one
#print axioms XuGap.ContinuumFields.pool_mul
#print axioms XuGap.ContinuumFields.pool_stable
#print axioms XuGap.ContinuumFields.prepare_word
#print axioms XuGap.ContinuumFields.pool_dense

end XuGap
