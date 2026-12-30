import LvcClaim

/-!
# Expand one arbitrary ordinary or reflected slot at a time
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LevelReadings

open SmoothProfiles
open scoped BigOperators
open Function
variable {r d : ℝ} {w : Window} {m n k : ℕ}
variable {S : Schwinger} {G : Points} {o : Ops}

theorem plain (pt : PointClauses S G o) (der : DerivativeClause G o)
    (T : Components n) (W : Label.dim n) (V : Fin k → Label)
    {F : Fin k → Test} (hF : TimeOrdered F) (j : Fin k) :
    S k (update V j (oneLabel o T W : Label)) F =
      ∑ γ ∈ multi n, S k (update V j (T γ W : Label)) (update F j (pd γ (F j))) := by
  rw [← slot_apply pt V hF,oneLabel_apply,map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have t := S_ders pt der (update V j (T γ W : Label)) hF j (dirs γ)
  rw [update_self,update_idem,length_dirs] at t
  rw [map_smul,slot_apply,smul_eq_mul]
  exact t.symm

theorem reflected (pt : PointClauses S G o) (rf : ReflectionClauses S G o)
    (der : DerivativeClause G o) (T : Components n) (W : Label.dim n) (V : Fin k → Label)
    {F : Fin k → Test} (hF : TimeOrdered F) (j : Fin k) {g : Test} (hj : F j = FieldNodes.theta g) :
    S k (update V j (o.star (oneLabel o T W))) F =
      ∑ γ ∈ multi n, S k (update V j (o.star (T γ W))) (update F j (FieldNodes.theta (pd γ g))) := by
  have e : update F j (FieldNodes.theta g) = F := by rw [← hj,update_eq_self]
  rw [← slot_apply pt V hF,oneLabel_apply,map_sum,map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have t := S_star_ders pt rf der V F j (T γ W) g (by rwa [e]) (dirs γ)
  rw [e,length_dirs] at t
  rw [LinearMap.map_smulₛₗ,map_smul,slot_apply,smul_eq_mul,map_pow,map_neg,map_one]
  exact t.symm

theorem expand_slot (pt : PointClauses S G o) (rf : ReflectionClauses S G o)
    (der : DerivativeClause G o) (T : Components n) (W : Label.dim n) (V : Fin k → Label)
    {F : Fin k → Test} (hF : TimeOrdered F) (j : Fin k) (b : Bool) (g : Test)
    (hj : F j = test b g) :
    S k (update V j (label o b (oneLabel o T W))) F =
      ∑ γ ∈ multi n, S k (update V j (label o b (T γ W))) (update F j (test b (pd γ g))) := by
  cases b
  · have e := plain pt der T W V hF j
    rw [hj] at e
    exact e
  exact reflected pt rf der T W V hF j hj

#print axioms LevelReadings.plain
#print axioms LevelReadings.reflected
#print axioms LevelReadings.expand_slot
end LevelReadings
