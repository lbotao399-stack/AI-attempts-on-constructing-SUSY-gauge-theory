import Step05ActualWickAssignedPathDifference432
import ActualThreeListBranchPathAllOutput432

/-! SAME actual fixed physical Open/Pair PathMatrix shape, changed
numerical coefficients only. Exact weighted all-output Wick
difference with actual base+reserve*delta physical path weights.
The true shared labels and complete signed target injection are
retained; no new row oracle or dense-matrix error comparison.
-/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickPhysicalKey851
  XuGap.ActualThreeListCompleteWick851 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualWickGeneratedBase851
open scoped BigOperators
variable {K Out:Type*}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)

local instance openOccurrenceFinite (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance pairOccurrenceFinite (i:Fin n)(j:K):Fintype (C.Path (key i) j):=
  C.finite (key i) j

/-- Base + reserve times actual coefficient discrepancy on one
fixed complete physical path shape with SAME path weights. -/
def actualPhysicalPathDifferenceRow432 {R S:Type*}[Fintype S](A:PathMatrix R S)
    (p m:∀i j,A.Path i j→ℂ)(t d:ℝ):Prop:=
  ∀i,∑j:S,∑q:A.Path i j,(‖m i j q‖+t*‖p i j q-m i j q‖)*A.weight i j q≤d

def actualOpenBasePrice432 (m:∀i j,O.Path i j→ℂ)(i:Fin n)(q:OpenOccurrence key O i):ℝ:=
  ‖m (key i) q.1 q.2‖*O.weight (key i) q.1 q.2

def actualOpenDeltaPrice432 (p m:∀i j,O.Path i j→ℂ)(i:Fin n)(q:OpenOccurrence key O i):ℝ:=
  ‖p (key i) q.1 q.2-m (key i) q.1 q.2‖*O.weight (key i) q.1 q.2

def actualPairBasePrice432 (m:∀i j,C.Path i j→ℂ)(i:Fin n)(j:K)(q:C.Path (key i) j):ℝ:=
  ‖m (key i) j q‖*C.weight (key i) j q

def actualPairDeltaPrice432 (p m:∀i j,C.Path i j→ℂ)(i:Fin n)(j:K)(q:C.Path (key i) j):ℝ:=
  ‖p (key i) j q-m (key i) j q‖*C.weight (key i) j q

/-- Actual weighted physical Wick all-output difference at common
shape and changed held row numerical coefficients. h is unchanged
and the exterior physical input weight h^n remains upstream. -/
theorem actualFixedPhysicalPathVectorDifference432
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)(h t s b:ℝ)
    (hh:0<h)(ht:1≤t)(hb:0<b)
    (hO:actualPhysicalPathDifferenceRow432 O oP oM t s)
    (hC:actualPhysicalPathDifferenceRow432 C cP cM t b)
    (hOw:weightGEOne O)(hCw:weightGEOne C):
    t*actualExteriorL1
      (actualWeightedPathVector key {O with coef:=oP} {C with coef:=cP} h-
       actualWeightedPathVector key {O with coef:=oM} {C with coef:=cM} h)≤
      (s+2*(Real.sqrt b/h))^n:=by
  unfold actualExteriorL1 actualWeightedPathVector
  simp_rw [map_sub,actualGeneratedFullVectorExact,originalActualBaseVector_coeff]
  let aP:=fun(i:Fin n)(q:OpenOccurrence key O i)=>oP (key i) q.1 q.2
  let aM:=fun(i:Fin n)(q:OpenOccurrence key O i)=>oM (key i) q.1 q.2
  let pP:=fun(i j:Fin n)(q:C.Path (key i) (key j))=>cP (key i) (key j) q
  let pM:=fun(i j:Fin n)(q:C.Path (key i) (key j))=>cM (key i) (key j) q
  change t*(∑out:Finset Out,‖originalActualBaseRead aP pP (fun _ q=>q.1) h out-
    originalActualBaseRead aM pM (fun _ q=>q.1) h out‖)≤_
  apply actualOriginalFiniteBaseDifferenceAllTargets432 aP aM pP pM (fun _ q=>q.1) h t b s ht hh hb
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
  · intro i
    unfold actualOpenBasePrice432 actualOpenDeltaPrice432
    rw [Fintype.sum_sigma]
    simp_rw [mul_assoc,←add_mul]
    exact hO (key i)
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

end Step17Source.Occupied.Marked
