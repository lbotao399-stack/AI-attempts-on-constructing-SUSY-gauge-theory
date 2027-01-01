import Step05ActualPhysicalAssignmentDifferencePreSum432

/-! Actual same physical keyed payload with changed scalar branch
factor and O/C numerical banks simultaneously. This stays before
the summation of the generated assignments. One reserve pays all
changes. -/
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

theorem actualPhysicalDifferenceRowPlus432 {I J:Type*}[Fintype J] (A:PathMatrix I J)
    (p m:∀i j,A.Path i j→ℂ)(t d:ℝ)(ht:1≤t)
    (hA:actualPhysicalPathDifferenceRow432 A p m t d):
    PathRow {A with coef:=p} d:=by
  intro i
  letI:∀j:J,Fintype (A.Path i j):=A.finite i
  apply (Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun q _=>?_))).trans (hA i)
  apply mul_le_mul_of_nonneg_right _ (A.weight_nonneg i j q)
  calc
    ‖p i j q‖=‖(p i j q-m i j q)+m i j q‖:=by congr 1;abel
    _≤‖p i j q-m i j q‖+‖m i j q‖:=norm_add_le _ _
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (p i j q-m i j q))]

def actualPhysicalScalarAssignmentDifferencePreSum432
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)
    (h:ℝ)(aP aM:ℂ):ℝ:=
  ∑d:∀i,SlotChoice (O:=OpenOccurrence key O)
      (P:=fun i j=>C.Path (key i) (key j)) i,
    ∑out:Finset Out,‖aP*generatedActualPayload
      (fun i q=>oP (key i) q.1 q.2) (fun i j=>cP (key i) (key j))
      (fun _ p=>p.1) h out d-
      aM*generatedActualPayload (fun i q=>oM (key i) q.1 q.2)
      (fun i j=>cM (key i) (key j)) (fun _ p=>p.1) h out d‖

theorem actualPhysicalScalarAssignmentDifference_cap432
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)
    (h t s b:ℝ)(aP aM:ℂ)
    (hh:0<h)(ht:1≤t)(hb:0<b)
    (hO:actualPhysicalPathDifferenceRow432 O oP oM t s)
    (hC:actualPhysicalPathDifferenceRow432 C cP cM t b)
    (hOw:weightGEOne O)(hCw:weightGEOne C):
    t*actualPhysicalScalarAssignmentDifferencePreSum432 key O C oP oM cP cM h aP aM≤
      (t*‖aP-aM‖+‖aM‖)*(s+2*(Real.sqrt b/h))^n:=by
  classical
  let r:ℝ:=(s+2*(Real.sqrt b/h))^n
  let Kp:=fun (d:∀i,SlotChoice (O:=OpenOccurrence key O)
      (P:=fun i j=>C.Path (key i) (key j)) i) (out:Finset Out)=>
    generatedActualPayload (fun i q=>oP (key i) q.1 q.2)
      (fun i j=>cP (key i) (key j)) (fun _ p=>p.1) h out d
  let Km:=fun (d:∀i,SlotChoice (O:=OpenOccurrence key O)
      (P:=fun i j=>C.Path (key i) (key j)) i) (out:Finset Out)=>
    generatedActualPayload (fun i q=>oM (key i) q.1 q.2)
      (fun i j=>cM (key i) (key j)) (fun _ p=>p.1) h out d
  have hPlus:∑d,∑out,‖Kp d out‖≤r:=by
    exact actualWeightedPathAssignmentPreSum_cap432 key {O with coef:=oP} {C with coef:=cP}
      h s b hh hb
      (actualPhysicalDifferenceRowPlus432 O oP oM t s ht hO)
      (actualPhysicalDifferenceRowPlus432 C cP cM t b ht hC) hOw hCw
  have hDelta:t*(∑d,∑out,‖Kp d out-Km d out‖)≤r:=
    actualPhysicalAssignmentDifferencePreSum_cap432 key O C oP oM cP cM h t s b hh ht hb hO hC hOw hCw
  change t*(∑d,∑out,‖aP*Kp d out-aM*Km d out‖)≤_
  have term (d:∀i,SlotChoice (O:=OpenOccurrence key O)
      (P:=fun i j=>C.Path (key i) (key j)) i) (out:Finset Out):
      ‖aP*Kp d out-aM*Km d out‖≤
        ‖aP-aM‖*‖Kp d out‖+‖aM‖*‖Kp d out-Km d out‖:=by
    rw [show aP*Kp d out-aM*Km d out=(aP-aM)*Kp d out+aM*(Kp d out-Km d out) by ring]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])
  calc
    _≤t*(∑d,∑out,‖aP-aM‖*‖Kp d out‖+‖aM‖*‖Kp d out-Km d out‖):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d _=>Finset.sum_le_sum (fun out _=>term d out))) (by linarith)
    _=(t*‖aP-aM‖)*(∑d,∑out,‖Kp d out‖)+
       ‖aM‖*(t*(∑d,∑out,‖Kp d out-Km d out‖)):=by
      simp_rw [Finset.sum_add_distrib,←Finset.mul_sum];ring
    _≤(t*‖aP-aM‖)*r+‖aM‖*r:=add_le_add
      (mul_le_mul_of_nonneg_left hPlus (mul_nonneg (by linarith) (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left hDelta (norm_nonneg _))
    _=_:=by ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalScalarAssignmentDifference_cap432
