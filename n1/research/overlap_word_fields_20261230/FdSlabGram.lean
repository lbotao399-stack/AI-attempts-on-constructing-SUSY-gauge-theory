import FdSlabClaim
import EbWGraph
import OsQuotient

/-!
# Identify the raw Euclidean block norm under the isometry to the physical space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection
namespace FieldReconstruction
variable {T : Theory} {I : Type}
variable {E : I → T.U.smooth} {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ}
variable {B : T.U.BorelCalculus} {C : ℝ≥0 → I → I}

theorem gram_read {S : Space I} :
    letI := S.normed
    letI := S.inner
    ∀ (U : S.H ≃ₗᵢ[ℂ] T.H), (∀ i, (E i : T.H) = U (vector S i)) → ∀ x : I →₀ ℂ,
      (WordEstimate.read E x : T.H) = U (S.read x) := by
  letI := S.normed
  letI := S.inner
  intro U e x
  refine OsReflection.generate (P := fun x => (WordEstimate.read E x : T.H) = U (S.read x))
    ?_ ?_ ?_ ?_ x
  · simp
  · intro y z a b
    simp only [map_add,Submodule.coe_add,a,b]
  · intro c y a
    simp only [map_smul,Submodule.coe_smul_of_tower,a]
  · intro i
    rw [read_atom,e]
    rfl

theorem gram_size {G : I → I → ℂ} {S : Space I} (k : OsReflection.Realizes G S) :
    letI := S.normed
    letI := S.inner
    ∀ (U : S.H ≃ₗᵢ[ℂ] T.H), (∀ i, (E i : T.H) = U (vector S i)) → ∀ x,
      SlabTransfer.size E x = gramSize G x := by
  letI := S.normed
  letI := S.inner
  intro U e x
  rw [SlabTransfer.size,gram_read (S := S) U e,U.norm_map,gramSize,← k.1 x x]
  rw [inner_self_eq_norm_sq_to_K]
  change ‖S.read x‖ = Real.sqrt (((‖S.read x‖ : ℂ)^2).re)
  rw [← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq (norm_nonneg _)]

theorem raw_thermal {G : I → I → ℂ} (e : ∀ x, SlabTransfer.size E x = gramSize G x)
    (h : RawThermal G C J) : GridThermal C E J := by
  intro V
  obtain ⟨j,N,D,p,a⟩ := h V
  refine ⟨j,N,D,p,fun g n x y => ?_⟩
  rw [e,e]
  exact a g n x y

theorem grid_move {P : tangent → I → I}
    (p : ∀ x : tangent, ∀ i, T.U.trans x (E i) = (E (P x i) : T.H))
    (a : GridTransport P J) : SpatialMove E J := by
  intro x
  exact ⟨P (gridShift x),fun i => Subtype.ext (p _ i).symm,a x⟩

#print axioms FieldReconstruction.gram_read
#print axioms FieldReconstruction.gram_size
#print axioms FieldReconstruction.raw_thermal
#print axioms FieldReconstruction.grid_move
end FieldReconstruction
