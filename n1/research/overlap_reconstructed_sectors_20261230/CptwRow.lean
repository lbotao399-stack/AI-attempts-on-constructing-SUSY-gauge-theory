import CptwLimit
import CptwClaim
import DtrEnd

/-!
# Use a single full-measure set for all labels and all scalar candidates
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
open ReconstructedSectors MeasurableSpace ProbabilityTheory
namespace SourcedLimits
variable {T : Theory}

variable {C : Central T} {A : Set (Sample T)} {r : A → C.Λ → (T.L × ℂ) →ₗ[ℂ] ℂ}

theorem cell_eq (a : EventTable C r) (j : A) (x : C.Λ) (b : T.L × ℂ) (k : ℕ) :
    cellRow C x j.val b k = (C.μ.real (countablePartitionSet k x))⁻¹ •
      ∫ y in countablePartitionSet k x, r j y b ∂C.μ := by
  rw [(a j b).2 _ (measurableSet_countablePartitionSet k x)]
  rfl

theorem cell_entry (a : EventTable C r) (j : A) (b : T.L × ℂ) :
    ∀ᵐ x ∂C.μ, Tendsto (cellRow C x j.val b) atTop (𝓝 (r j x b)) := by
  letI := C.prob
  filter_upwards [recover_complex (a j b).1] with x h
  exact h.congr fun k => (cell_eq a j x b k).symm

theorem cell_row (l : LabelSpaces T) (a : EventTable C r) (j : A) :
    ∀ᵐ x ∂C.μ, ∀ b, Tendsto (cellRow C x j.val b) atTop (𝓝 (r j x b)) := by
  obtain ⟨B,cB,u⟩ := labels_span l
  letI := cB.to_subtype
  have e := ae_all_iff.mpr fun v : B => cell_entry a j (v.val,0)
  filter_upwards [e,cell_entry a j (0,1)] with x g h
  let p (b : T.L × ℂ) := Tendsto (cellRow C x j.val b) atTop (𝓝 (r j x b))
  have add (b d) (hb : p b) (hd : p d) : p (b + d) := by
    unfold p at *
    rw [map_add]
    apply (hb.add hd).congr
    intro k
    simp only [cell_eq a,map_add,integral_add (a j b).1.integrableOn
      (a j d).1.integrableOn,smul_add]
  have scale (c : ℂ) (b) (hb : p b) : p (c • b) := by
    unfold p at *
    rw [map_smul]
    apply (hb.const_smul c).congr
    intro k
    simp only [cell_eq a,map_smul,smul_eq_mul,integral_const_mul,Complex.real_smul]
    ring
  have lin (V : T.L) : p (V,0) := by
    have k : V ∈ Submodule.span ℂ B := u ▸ Submodule.mem_top
    induction k using Submodule.span_induction with
    | mem v hv => exact g ⟨v,hv⟩
    | zero => simpa only [zero_smul] using scale 0 (0,1) h
    | add x y _ _ r s =>
      rw [show (x + y, (0 : ℂ)) = (x,0) + (y,0) by simp]
      exact add _ _ r s
    | smul c x _ hx =>
      rw [show (c • x, (0 : ℂ)) = c • (x,0) by simp]
      exact scale c _ hx
  rintro ⟨V,c⟩
  rw [show (V,c) = (V,0) + c • (0,1) by simp]
  exact add _ _ (lin V) (scale c _ h)

#print axioms SourcedLimits.cell_eq
#print axioms SourcedLimits.cell_entry
#print axioms SourcedLimits.cell_row
end SourcedLimits
