import DtrClaim

/-!
# Eliminate the unknown scalar by solving only for the label coordinates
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

theorem solve {W ι : Type} [AddCommGroup W] [Module ℂ W] [Fintype ι]
    (r : ι → W →ₗ[ℂ] ℂ) (t : W →ₗ[ℂ] ℂ)
    (h : ∀ x, (∀ j, r j x = 0) → t x = 0) :
    ∃ c : ι → ℂ, ∀ x, ∑ j, c j * r j x = t x := by
  classical
  let R : W →ₗ[ℂ] ι → ℂ := LinearMap.pi r
  have u : t ∈ LinearMap.range R.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro x hx
    exact h x fun j => congrFun (LinearMap.mem_ker.mp hx) j
  obtain ⟨f,hf⟩ := u
  refine ⟨fun j => f (Pi.single j 1),fun x => ?_⟩
  have e (j : ι) : f (Pi.single j 1) * r j x = f (Pi.single j (R x j)) := by
    have eq : Pi.single j (R x j) = r j x • (Pi.single j 1 : ι → ℂ) := by
      ext i
      by_cases h : i = j
      · subst i
        simp [R]
      · simp [Pi.single_eq_of_ne h]
    rw [eq,map_smul,smul_eq_mul,mul_comm]
  simp_rw [e]
  rw [← map_sum,Finset.univ_sum_single]
  exact DFunLike.congr_fun hf x

theorem interpolate {n : ℕ} {ι : Type} (r : ι → (T.L × ℂ) →ₗ[ℂ] ℂ)
    (h : Separates T r) (u : T.dim n →ₗ[ℂ] ℂ) :
    ∃ (s : Finset ι) (c : ↥s → ℂ), ∀ v : T.dim n × ℂ,
      ∑ j : ↥s, c j * r j.val (liftPair T n v) = u v.1 := by
  obtain ⟨s,p⟩ := h n
  refine ⟨s,solve (fun j : ↥s => (r j.val).comp (liftPair T n))
    (u.comp (LinearMap.fst ℂ (T.dim n) ℂ)) ?_⟩
  intro v hv
  have a : v.1 = 0 := Subtype.ext (p v.1 v.1.property v.2 fun j hj => hv ⟨j,hj⟩)
  change u v.1 = 0
  rw [a,map_zero]

#print axioms SourcedLimits.solve
#print axioms SourcedLimits.interpolate
end SourcedLimits
