import Step05ActualFixedPhysicalPathMatrixDifference432
import ActualPhysicalPathAssignmentsPreSum432

/-! Stronger same actual guarded assignment difference BEFORE the
signed assignment sum. Exact original valid matching/target roster,
same physical weight and original h normalization. This is the
actual chronological pre-sum receiver; cross-chart physical hCost
and numerical guard rates remain explicit. -/
noncomputable section
open scoped BigOperators
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualWickRecordDecoration851
  ActualWickUniqueness851 ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
  ActualOrderedPathProduct851 ActualExteriorCoefficientRead851 ActualGeneratedPathRow851
  ActualCanonicalOpenWord851 XuGap.MagneticGrid
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]
theorem actualOriginalFiniteAssignmentDifferencePreSum432
    (aP aM:∀i,O i→ℂ)(cP cM:∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(h t b s:ℝ)(ht:1≤t)(hh:0<h)(hb:0<b)
    (wo do_:∀i,O i→ℝ)(wp dp:∀i j,P i j→ℝ)
    (ho:∀i p,‖aM i p‖≤wo i p)(hp:∀i j p,‖cM i j p‖≤wp i j p)
    (hdO:∀i p,‖aP i p-aM i p‖≤do_ i p)(hdP:∀i j p,‖cP i j p-cM i j p‖≤dp i j p)
    (hopen:∀i,∑p,wo i p+t*do_ i p≤s)
    (hpair:∀i,∑j,∑p,wp i j p+t*dp i j p≤b):
    t*(∑d:∀i,SlotChoice (O:=O) (P:=P) i,∑out:Finset Out,
      ‖generatedActualPayload aP cP target h out d-
        generatedActualPayload aM cM target h out d‖)≤(s+2*(Real.sqrt b/h))^n:=by
  classical
  have ht0:0≤t:=by linarith
  have hu:0<Real.sqrt b/h:=div_pos (Real.sqrt_pos.2 hb) hh
  let W:=fun(d:∀i,SlotChoice (O:=O) (P:=P) i)=>
    actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
      (fun _ q=>actualPathChoiceKey q)
      (fun i q=>actualPathChoiceWeight (fun p=>wo i p+t*do_ i p)
        (fun j p=>wp i j p+t*dp i j p) h q) d
  calc
    _=∑d:∀i,SlotChoice (O:=O) (P:=P) i,
      t*(∑out:Finset Out,‖generatedActualPayload aP cP target h out d-
        generatedActualPayload aM cM target h out d‖):=by rw [Finset.mul_sum]
    _≤∑d,W d:=Finset.sum_le_sum (fun d _=>
      actualGeneratedPayloadDifferenceAllTargets432 aP aM cP cM target h t ht hh
        wo do_ wp dp ho hp hdO hdP d)
    _≤_:=by
      have bound:=actualFullPathMatchingAggregate851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q)
        (fun i q=>actualPathChoiceWeight (fun p=>wo i p+t*do_ i p)
          (fun j p=>wp i j p+t*dp i j p) h q)
        (Real.sqrt b/h) (s+2*(Real.sqrt b/h)) hu
        (fun i q=>actualPathWeightNonneg _ _ h
          (fun p=>add_nonneg ((norm_nonneg _).trans (ho i p))
            (mul_nonneg ht0 ((norm_nonneg _).trans (hdO i p))))
          (fun j p=>add_nonneg ((norm_nonneg _).trans (hp i j p))
            (mul_nonneg ht0 ((norm_nonneg _).trans (hdP i j p)))) q)
        (fun i=>actualGeneratedPathRow _ _ h b s hh hb (hopen i) (hpair i))
      simpa [W] using bound

end XuGap.ActualWickGeneratedBase851

namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickPhysicalKey851
  XuGap.ActualThreeListCompleteWick851 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualWickGeneratedBase851 XuGap.ActualRecordPathAssignments851
variable {K Out:Type*}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)
local instance openOccurrenceFinite (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance pairOccurrenceFinite (i:Fin n)(j:K):Fintype (C.Path (key i) j):=
  C.finite (key i) j

def actualPhysicalAssignmentDifferencePreSum432
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)(h:ℝ):ℝ:=
  ∑d:∀i,SlotChoice (O:=OpenOccurrence key O)
      (P:=fun i j=>C.Path (key i) (key j)) i,
    ∑out:Finset Out,‖generatedActualPayload
      (fun i q=>oP (key i) q.1 q.2) (fun i j=>cP (key i) (key j))
      (fun _ p=>p.1) h out d-
      generatedActualPayload (fun i q=>oM (key i) q.1 q.2)
      (fun i j=>cM (key i) (key j)) (fun _ p=>p.1) h out d‖

theorem actualPhysicalAssignmentDifferencePreSum_cap432
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)(h t s b:ℝ)
    (hh:0<h)(ht:1≤t)(hb:0<b)
    (hO:actualPhysicalPathDifferenceRow432 O oP oM t s)
    (hC:actualPhysicalPathDifferenceRow432 C cP cM t b)
    (hOw:weightGEOne O)(hCw:weightGEOne C):
    t*actualPhysicalAssignmentDifferencePreSum432 key O C oP oM cP cM h≤
      (s+2*(Real.sqrt b/h))^n:=by
  unfold actualPhysicalAssignmentDifferencePreSum432
  let aP:=fun(i:Fin n)(q:OpenOccurrence key O i)=>oP (key i) q.1 q.2
  let aM:=fun(i:Fin n)(q:OpenOccurrence key O i)=>oM (key i) q.1 q.2
  let pP:=fun(i j:Fin n)(q:C.Path (key i) (key j))=>cP (key i) (key j) q
  let pM:=fun(i j:Fin n)(q:C.Path (key i) (key j))=>cM (key i) (key j) q
  apply actualOriginalFiniteAssignmentDifferencePreSum432 aP aM pP pM (fun _ q=>q.1) h t b s ht hh hb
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
#print axioms Step17Source.Occupied.Marked.actualPhysicalAssignmentDifferencePreSum_cap432
