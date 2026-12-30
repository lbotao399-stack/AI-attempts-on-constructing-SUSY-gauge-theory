import RowActual
import TwnEnd

/-!
# Recovering the full linear rows from countably many scalar comparisons
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

variable {C : Central T} {A : Set (Sample T)} {r s : A → C.Λ → (T.L × ℂ) →ₗ[ℂ] ℂ}

theorem compare_entry (a : EventTable C r) (b : EventTable C s) (j : A) (u : T.L × ℂ) :
    ∀ᵐ x ∂C.μ, r j x u = s j x u := by
  letI := C.prob
  obtain ⟨i,v⟩ := a j u
  obtain ⟨k,w⟩ := b j u
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => i.integrableOn) (fun _ _ _ => k.integrableOn)
    (fun E e _ => (v E e).trans (w E e).symm)

theorem row_ext {B : Set T.L} (b : Submodule.span ℂ B = ⊤)
    {f g : (T.L × ℂ) →ₗ[ℂ] ℂ} (e : f (0,1) = g (0,1)) (h : ∀ V ∈ B, f (V,0) = g (V,0)) :
    f = g := by
  have i (V : T.L) : f (V,0) = g (V,0) := by
    have k : V ∈ Submodule.span ℂ B := b ▸ Submodule.mem_top
    induction k using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact (map_zero f).trans (map_zero g).symm
    | add x y _ _ p q =>
      rw [show (x + y, (0 : ℂ)) = (x,0) + (y,0) by simp,map_add,map_add,p,q]
    | smul c x _ p =>
      rw [show (c • x, (0 : ℂ)) = c • (x,0) by simp,map_smul,map_smul,p]
  apply LinearMap.ext
  rintro ⟨V,c⟩
  rw [show (V,c) = (V,0) + c • (0,1) by simp,map_add,map_add,map_smul,map_smul,i,e]

theorem table_unique (h : LabelSpaces T) (k : A.Countable) (a : EventTable C r) (b : EventTable C s) :
    ∀ᵐ x ∂C.μ, ∀ j, r j x = s j x := by
  obtain ⟨B,cB,u⟩ := labels_span h
  letI := cB.to_subtype
  letI := k.to_subtype
  rw [ae_all_iff]
  intro j
  have v : ∀ᵐ x ∂C.μ, ∀ V : B, r j x (V.val,0) = s j x (V.val,0) :=
    ae_all_iff.mpr fun V => compare_entry a b j (V.val,0)
  filter_upwards [v,compare_entry a b j (0,1)] with x t e
  exact row_ext u e fun V hV => t ⟨V,hV⟩

#print axioms ReconstructedSectors.compare_entry
#print axioms ReconstructedSectors.row_ext
#print axioms ReconstructedSectors.table_unique
end ReconstructedSectors
