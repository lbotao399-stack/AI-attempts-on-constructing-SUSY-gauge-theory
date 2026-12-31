import VfnClaim
import VfvEnd
import VfoEnd

/-!
# Translate through the midpoint and reflect the first slot
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

variable {x y : E4}
open Recon PointProfiles
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}

theorem pair_zero (tr : TranslationClause G) (b : Built S G o M)
    (hk : IsHeat κ) (a : PointField M.T κ A)
    (z : ∀ x : E4, 0 < x 0 → atOne (M := M) A V x = 0) :
    First G (o.star V) := by
  intro W u e
  let t := -((u 0 0 + u 1 0)/2)
  let v := fun i => u i + t • e0
  have l : 0 < FieldNodes.flip (v 0) 0 := by
    rw [FieldNodes.flip_zero]
    simp [v,e0,t]
    linarith
  have r : 0 < v 1 0 := by
    simp [v,e0,t]
    linarith
  have h := joint b hk a (fun _ : Fin 1 => V) (fun _ : Fin 1 => W)
    (fun _ => FieldNodes.flip (v 0)) (fun _ => v 1) (positive_mem l) (positive_mem r)
  have q : joined (fun _ : Fin 1 => FieldNodes.flip (v 0)) (fun _ : Fin 1 => v 1) = v := by
    funext i
    fin_cases i
    · exact FieldNodes.flip_flip _
    · rfl
  rw [q,pair_labels] at h
  rw [← tr 2 (t • e0) u _ (pair_injective e)]
  change G 2 v (pairLabels o V W) = 0
  rw [← h]
  change ⟪atOne (M := M) A V (FieldNodes.flip (v 0)),_⟫_ℂ = 0
  rw [z _ l,inner_zero_left]

theorem reflect_null (rf : ReflectionClauses S G o) (b : Built S G o M)
    (h : o.star V ∈ FieldNodes.null G) : V ∈ FieldNodes.null G := by
  rw [← b.ker,LinearMap.mem_ker] at h ⊢
  have k := rf.star_star V
  rw [← b.ker,LinearMap.mem_ker,map_sub,← b.star,h,map_zero,zero_sub,neg_eq_zero] at k
  exact k

#print axioms VacuumTestsFree.pair_zero
#print axioms VacuumTestsFree.reflect_null
end VacuumTestsFree
