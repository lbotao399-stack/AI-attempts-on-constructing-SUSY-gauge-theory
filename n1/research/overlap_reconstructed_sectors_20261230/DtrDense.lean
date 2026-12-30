import DtrCover
import DtrDual

/-!
# A countable dense menu suffices even for singular scalar columns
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
open ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

variable {C : Central T} {A : Set (Sample T)} {r : A → C.Λ → (T.L × ℂ) →ₗ[ℂ] ℂ}

theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  unfold tolerance
  positivity

theorem near_inverse {ι : Type} [Fintype ι] {m : ℕ} (u : ι → Fin m → ℂ) (z : Fin m → ℂ)
    (c : ι → ℂ) (h : ∀ j, ∑ i, c i * u i j = z j) {D : Set (ι → ℂ)} (d : Dense D) (k : ℕ) :
    ∃ w ∈ D, ∀ j, ‖(∑ i, w i * u i j) - z j‖ < tolerance k := by
  let B := {w : ι → ℂ | ∀ j, ‖(∑ i, w i * u i j) - z j‖ < tolerance k}
  have o : IsOpen B := by
    simp only [B,setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt _ continuous_const
    fun_prop
  refine d.exists_mem_open o ⟨c,fun j => ?_⟩
  rw [h j,sub_self,norm_zero]
  exact tolerance_pos k

theorem countable_inverse (a : EventTable C r) (ca : A.Countable)
    (p : ∀ᵐ x ∂C.μ, Separates T (fun i => r i x))
    {n m : ℕ} (b : Fin m → T.dim n × ℂ) (u : T.dim n →ₗ[ℂ] ℂ) (k : ℕ) :
    LocalTests C A (fun i => liftPair T n (b i)) (fun i => u (b i).1) k := by
  classical
  letI := ca.to_subtype
  choose D cnt den using fun s : Finset A => TopologicalSpace.exists_countable_dense (↥s → ℂ)
  letI (s : Finset A) := (cnt s).to_subtype
  let I := Σ s : Finset A, ↥(D s)
  apply from_cover a (fun i : I => i.1) (fun i => i.2.val)
  filter_upwards [p] with x hx
  obtain ⟨s,c,h⟩ := interpolate (fun j => r j x) hx u
  obtain ⟨w,v,o⟩ := near_inverse (fun (j : ↥s) i => r j.val x (liftPair T n (b i)))
    (fun i => u (b i).1) c (fun i => h (b i)) (den s) k
  refine ⟨⟨s,w,v⟩,fun i => ?_⟩
  rw [decode_apply]
  exact o i

#print axioms SourcedLimits.tolerance_pos
#print axioms SourcedLimits.near_inverse
#print axioms SourcedLimits.countable_inverse
end SourcedLimits
