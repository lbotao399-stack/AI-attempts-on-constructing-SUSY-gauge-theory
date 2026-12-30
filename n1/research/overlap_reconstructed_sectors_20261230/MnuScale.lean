import MnuAtoms
import MnuEnd

/-!
# Cells of zero measure contribute no error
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

variable {C : Central T} {A : Set (Sample T)} {m : ℕ}

theorem scale_attempt (x : C.Λ) (q : ℕ) (b : T.L × ℂ) (z : ℂ)
    (s : Finset A) (c : ↥s → ℂ) (k : ℕ)
    (hp : C.μ.real (countablePartitionSet q x) ≠ 0) :
    let D := countablePartitionSet q x
    ‖(∑ j : ↥s, c j * eventValue C D j.val.val b) - C.μ.real D • z‖ ≤
      C.μ.real D * tolerance k ↔ ‖attempt C s c x b q - z‖ ≤ tolerance k := by
  let D := countablePartitionSet q x
  have h : 0 < C.μ.real D := lt_of_le_of_ne measureReal_nonneg hp.symm
  have e : C.μ.real D • (attempt C s c x b q - z) =
      (∑ j : ↥s, c j * eventValue C D j.val.val b) - C.μ.real D • z := by
    rw [smul_sub,attempt,Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change C.μ.real D • (c i * ((C.μ.real D)⁻¹ • eventValue C D i.val.val b)) = _
    rw [mul_smul_comm,smul_smul,mul_inv_cancel₀ hp,one_smul]
  dsimp only
  rw [← e,norm_smul,Real.norm_eq_abs,abs_of_pos h]
  exact ⟨fun p => le_of_mul_le_mul_left p h,fun p => mul_le_mul_of_nonneg_left p h.le⟩

theorem failure_sum (q : ℕ) (b : Fin m → T.L × ℂ) (z : Fin m → ℂ) (k : ℕ)
    {I : Type} (s : I → Finset A) (c : ∀ i, ↥(s i) → ℂ) :
    failedMass C.μ q (reject C b z k s c) =
    C.μ {x | ¬ ∃ i, ∀ a, ‖attempt C (s i) (c i) x (b a) q - z a‖ ≤ tolerance k} := by
  letI := C.prob
  rw [failedMass_eq]
  apply measure_congr
  filter_upwards [cell_positive (μ := C.μ) q] with x hx
  apply propext
  simp only [mem_setOf_eq,reject]
  exact not_congr (exists_congr fun i => forall_congr' fun a =>
    scale_attempt x q (b a) (z a) (s i) (c i) k hx)

#print axioms SourcedLimits.scale_attempt
#print axioms SourcedLimits.failure_sum
end SourcedLimits
