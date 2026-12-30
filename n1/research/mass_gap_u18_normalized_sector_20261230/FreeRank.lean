import PhysicalSector.GradedRead
import PhysicalSector.InvariantLift
import PhysicalSector.FreeDimensions

/-! All weights. The invariant free space is covered by the sum of
the homogeneous images. Their product injects into the actual free
quotient of the classical labels, with all commutators retained. -/
noncomputable section
open LatticeGap LatticeDag.RingSplit.FreeModel LatticeDag.FieldNodes Module
namespace PhysicalSector

def rawLabel (n : ℕ) : lengths n →ₗ[ℂ] Label :=
  (classicalZero.mkQ.comp (assembleLengths n)).codRestrict labels fun x =>
    Submodule.mem_iSup_of_mem n (show classicalZero.mkQ (assembleLengths n x) ∈ labelsUpTo n from
      ⟨_,assembleLengths_mem x,rfl⟩)

theorem rawLabel_mem {n : ℕ} (x : lengths n) : rawLabel n x ∈ Label.dim n :=
  show classicalZero.mkQ (assembleLengths n x) ∈ labelsUpTo n from
    ⟨_,assembleLengths_mem x,rfl⟩

set_option synthInstance.maxHeartbeats 120000 in
theorem rawLabel_injective (n : ℕ) :
    Function.Injective (freeNull.mkQ.comp (rawLabel n)) := by
  refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr ?_)
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  apply lengths_zero
  intro Φ hf
  have h : Φ.eval (classicalZero.mkQ (assembleLengths n x)) = 0 :=
    (Submodule.mem_iInf _).mp hx ⟨Φ,hf⟩
  rw [Smooth.eval, Submodule.mkQ_apply, Submodule.liftQ_apply] at h
  exact h

def sumSymbols (n : ℕ) : lengths n →ₗ[ℂ] Alg :=
  ∑ k : Fin (n+1), (symbolRange n k.val).subtype.comp (LinearMap.proj k)

theorem low_covered (n : ℕ) : Low n ≤ LinearMap.range (sumSymbols n) := by
  intro y hy
  obtain ⟨q,hq,e⟩ := invariant_lift n y hy
  let x : lengths n := fun k => ⟨jetSymbol (q k),⟨⟨q k,hq k⟩,rfl⟩⟩
  refine ⟨x, ?_⟩
  simp only [sumSymbols, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply]
  exact e

theorem free_rank_all (n : ℕ) :
    freeM.d n + finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n) := by
  haveI := length_finite n
  haveI := labelDim_finite n
  have low : finrank ℂ (Low n) ≤ finrank ℂ (lengths n) :=
    (Submodule.finrank_mono (low_covered n)).trans (sumSymbols n).finrank_range_le
  let L := freeNull.mkQ.comp (Label.dim n).subtype
  have le : LinearMap.range (freeNull.mkQ.comp (rawLabel n)) ≤ LinearMap.range L := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,rawLabel_mem x⟩,rfl⟩
  have a := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj (rawLabel_injective n)] at a
  have b := LinearMap.finrank_range_add_finrank_ker L
  have c : LinearMap.ker L = freeNull.comap (Label.dim n).subtype := by
    unfold L
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [c, finrank_comap_subtype] at b
  exact (Nat.add_le_add_right (low.trans a) _).trans b.le

theorem free_count : FreeCount := fun n _ => free_rank_all n

#print axioms PhysicalSector.rawLabel
#print axioms PhysicalSector.rawLabel_mem
#print axioms PhysicalSector.rawLabel_injective
#print axioms PhysicalSector.sumSymbols
#print axioms PhysicalSector.low_covered
#print axioms PhysicalSector.free_rank_all
#print axioms PhysicalSector.free_count
end PhysicalSector
