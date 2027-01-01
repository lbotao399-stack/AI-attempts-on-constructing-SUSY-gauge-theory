import Step05ActualFirstNearGeneratedAssignmentPreSum432

/-! Original physical O/C matrix labels and true injective branch
key. Near-cap varies only by actual selected source slot. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickPhysicalKey851
  XuGap.ActualThreeListCompleteWick851 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualWickGeneratedBase851 XuGap.ActualRecordPathAssignments851
open scoped BigOperators
variable {K Out:Type*}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)
local instance openOccurrenceFinite432 (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance pairOccurrenceFinite432 (i:Fin n)(j:K):Fintype (C.Path (key i) j):=
  C.finite (key i) j

theorem actualFirstNearPhysicalAssignmentDifferencePreSum432
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)(h t B b:ℝ)
    (hh:0<h)(ht:1≤t)(hb:0<b)(near:Finset (Fin n))(s:Fin n→ℝ)
    (hO:∀i:Fin n,∑q:OpenOccurrence key O i,
      actualOpenBasePrice432 key O oM i q+t*actualOpenDeltaPrice432 key O oP oM i q≤s i)
    (hC:actualPhysicalPathDifferenceRow432 C cP cM t b)
    (hOw:weightGEOne O)(hCw:weightGEOne C)
    (hslot:∀i,s i+2*(Real.sqrt b/h)≤if i∈near then B else 1):
    t*actualPhysicalAssignmentDifferencePreSum432 key O C oP oM cP cM h≤B^near.card:=by
  unfold actualPhysicalAssignmentDifferencePreSum432
  let aP:=fun(i:Fin n)(q:OpenOccurrence key O i)=>oP (key i) q.1 q.2
  let aM:=fun(i:Fin n)(q:OpenOccurrence key O i)=>oM (key i) q.1 q.2
  let pP:=fun(i j:Fin n)(q:C.Path (key i) (key j))=>cP (key i) (key j) q
  let pM:=fun(i j:Fin n)(q:C.Path (key i) (key j))=>cM (key i) (key j) q
  apply actualFirstNearGeneratedAssignmentDifferencePreSum432 aP aM pP pM
    (fun _ q=>q.1) h t b B ht hh hb near s
    (actualOpenBasePrice432 key O oM) (actualOpenDeltaPrice432 key O oP oM)
    (fun i j=>actualPairBasePrice432 key C cM i (key j))
    (fun i j=>actualPairDeltaPrice432 key C cP cM i (key j))
  · intro i q
    exact le_mul_of_one_le_right (norm_nonneg _) (hOw (key i) q.1 q.2)
  · intro i j q
    exact le_mul_of_one_le_right (norm_nonneg _) (hCw (key i) (key j) q)
  · intro i q
    exact le_mul_of_one_le_right (norm_nonneg _) (hOw (key i) q.1 q.2)
  · intro i j q
    exact le_mul_of_one_le_right (norm_nonneg _) (hCw (key i) (key j) q)
  · exact hO
  · intro i
    have hW (j:K)(q:C.Path (key i) j):0≤actualPairBasePrice432 key C cM i j q+
      t*actualPairDeltaPrice432 key C cP cM i j q:=by
      unfold actualPairBasePrice432 actualPairDeltaPrice432
      have ht0:0≤t:=by linarith
      positivity
    apply (actualFullTargetRestrictedSum key
      (fun i j q=>actualPairBasePrice432 key C cM i j q+
        t*actualPairDeltaPrice432 key C cP cM i j q) (fun j q=>hW j q) i).trans
    unfold actualPairBasePrice432 actualPairDeltaPrice432
    simp_rw [mul_assoc,←add_mul]
    exact hC (key i)
  · exact hslot

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNearPhysicalAssignmentDifferencePreSum432
