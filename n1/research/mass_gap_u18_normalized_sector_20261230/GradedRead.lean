import PhysicalSector.SymbolNull
import LatticeGap.Checks.Dim

/-! Choose linear sections separately in each word length. Vanishing
in the actual free quotient forces their coefficients to vanish successively,
even though evaluation of an individual factor is nonlinear. -/
noncomputable section
open LatticeGap LatticeDag.RingSplit.FreeModel
namespace PhysicalSector

def lengthSymbol (n k : ℕ) : ↥(lengthSpace k ⊓ polyDim n) →ₗ[ℂ] Alg :=
  jetSymbol.toLinearMap.comp (lengthSpace k ⊓ polyDim n).subtype

abbrev symbolRange (n k : ℕ) := LinearMap.range (lengthSymbol n k)

abbrev lengths (n : ℕ) := (k : Fin (n+1)) → ↥(symbolRange n k.val)

theorem length_finite (n : ℕ) : FiniteDimensional ℂ (lengths n) := by
  haveI (k : ℕ) : FiniteDimensional ℂ ↥(lengthSpace k ⊓ polyDim n) :=
    Submodule.finiteDimensional_of_le
      (show lengthSpace k ⊓ polyDim n ≤ polyDim n from inf_le_right)
  haveI (k : ℕ) : FiniteDimensional ℂ (symbolRange n k) := by unfold symbolRange; infer_instance
  unfold lengths
  infer_instance

theorem section_range {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (L : V →ₗ[ℂ] W) :
    ∃ g : LinearMap.range L →ₗ[ℂ] V, L.rangeRestrict.comp g = LinearMap.id :=
  L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict

theorem section_exists (n k : ℕ) :
    ∃ f : symbolRange n k →ₗ[ℂ] Raw,
      (∀ x, f x ∈ lengthSpace k ⊓ polyDim n) ∧ ∀ x, jetSymbol (f x) = x.val := by
  let L := lengthSymbol n k
  obtain ⟨g,hg⟩ := section_range L
  exact ⟨(lengthSpace k ⊓ polyDim n).subtype.comp g, fun x => (g x).property,
    fun x => congrArg Subtype.val (DFunLike.congr_fun hg x)⟩

def liftLength (n k : ℕ) : symbolRange n k →ₗ[ℂ] Raw := (section_exists n k).choose

theorem liftLength_mem {n k : ℕ} (x : symbolRange n k) :
    liftLength n k x ∈ lengthSpace k ⊓ polyDim n :=
  (section_exists n k).choose_spec.1 x

theorem liftLength_read {n k : ℕ} (x : symbolRange n k) :
    jetSymbol (liftLength n k x) = x.val :=
  (section_exists n k).choose_spec.2 x

def assembleLengths (n : ℕ) : lengths n →ₗ[ℂ] Raw :=
  ∑ k : Fin (n+1), (liftLength n k.val).comp (LinearMap.proj k)

theorem assembleLengths_apply {n : ℕ} (x : lengths n) :
    assembleLengths n x = ∑ k : Fin (n+1), liftLength n k.val (x k) := by
  simp only [assembleLengths, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

theorem assembleLengths_mem {n : ℕ} (x : lengths n) :
    assembleLengths n x ∈ polyDim n := by
  rw [assembleLengths_apply]
  exact Submodule.sum_mem _ fun k _ => (liftLength_mem (x k)).2

theorem lengths_zero {n : ℕ} (x : lengths n)
    (h : ∀ Φ : Smooth, Φ.Free → Φ.value (assembleLengths n x) = 0) :
    x = 0 := by
  simp only [assembleLengths_apply] at h
  funext k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    apply Subtype.ext
    rw [← liftLength_read]
    exact first_symbol (fun j : Fin (n+1) => liftLength n j.val (x j))
      (fun j => (liftLength_mem (x j)).1) k
      (fun j hj => by simp only [ih j hj, Pi.zero_apply, map_zero]) h

#print axioms PhysicalSector.lengthSymbol
#print axioms PhysicalSector.symbolRange
#print axioms PhysicalSector.lengths
#print axioms PhysicalSector.length_finite
#print axioms PhysicalSector.section_range
#print axioms PhysicalSector.section_exists
#print axioms PhysicalSector.liftLength
#print axioms PhysicalSector.liftLength_mem
#print axioms PhysicalSector.liftLength_read
#print axioms PhysicalSector.assembleLengths
#print axioms PhysicalSector.assembleLengths_apply
#print axioms PhysicalSector.assembleLengths_mem
#print axioms PhysicalSector.lengths_zero
end PhysicalSector
