import GnGlobalClaim

/-!
# The finite sections form a module under pointwise multiplication
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum SectorGNS
namespace SectorIntegral
variable {T : Theory} {X : Type} [TopologicalSpace X]


theorem apply_mul (Q : X → Fiber T) (f : C(X,ℂ)) (u : Code T X) (x : X) :
    letI := (Q x).normed
    letI := (Q x).inner
    evaluate Q x (mulCode T f u) = f x • evaluate Q x u := by
  letI := (Q x).normed
  letI := (Q x).inner
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,smul_zero]
  | add u v i j => rw [map_add,map_add,i,j,map_add,smul_add]
  | single a c =>
    rw [mulCode,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,evaluate,
        Finsupp.linearCombination_single,Finsupp.linearCombination_single,
        ContinuousMap.mul_apply,← smul_smul,smul_comm c]

#print axioms SectorIntegral.apply_mul
end SectorIntegral
