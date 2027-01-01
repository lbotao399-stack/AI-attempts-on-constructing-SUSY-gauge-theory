import ActualOldDerivativeMarkedSlotPrice432
import ActualThreeListPhysicalWeightedRead432

/-! Termwise (NOT full d-sum) physical h weight by the
literal valid matching auxiliary cancellation. One h per
input slot: open h passes to output letter, send h/h²=1/h,
accept h. The genuine actual send/accept bijection cancels
the latter factors. Invalid structural records are zero.
This applies before any fixed component mask. -/
namespace XuGap.ActualWickGeneratedBase851
open Step17Source.Occupied.Marked
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualWickRecordDecoration851
  ActualWickUniqueness851 ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
  ActualOrderedPathProduct851 ActualExteriorCoefficientRead851 ActualGeneratedPathRow851
  ActualCanonicalOpenWord851 XuGap.MagneticGrid
open scoped BigOperators
noncomputable section
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]
local notation "Ext" => ExteriorAlgebra ℂ (Out→₀ℂ)

private theorem actualOldListSmulProducts432 {S:Type}
    (l:List S)(s:S→ℂ)(v:S→Ext):
    (l.map (fun i=>s i • v i)).prod=
      (l.map s).prod • (l.map v).prod:=by
  induction l with
  | nil=>simp
  | cons i l ih=>
    simp only [List.map_cons,List.prod_cons,ih]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]

/-- One actual input slot h, on its literal open/send/accept
kernel. The existing actualPathAux normalizer uses the same
h at EVERY slot, so the valid matching cancels it exactly. -/
theorem actualOldChosenSlotWeight432
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (h:ℝ)(hh:0<h)(i:Fin n)(d:SlotChoice (O:=O)(P:=P) i):
    (h:ℂ) • assignedTrueKernel a c target h i d=
      (actualPathAux851 h (actualPathChoiceKey d):ℂ) •
        actualExteriorLetterWeightMap (h:ℂ) (assignedTrueKernel a c target 1 i d):=by
  have hn:(h:ℂ)≠0:=by exact_mod_cast hh.ne'
  rcases d with o|(p|u)
  · simp only [actualPathChoiceKey,actualPathAux851,assignedTrueKernel,Complex.ofReal_one,one_smul]
    unfold actualExteriorLetterWeightMap
    rw [ExteriorAlgebra.map_apply_ι,LinearMap.smul_apply,LinearMap.id_coe,id_eq,map_smul]
  · simp only [actualPathChoiceKey,actualPathAux851,assignedTrueKernel,
      Complex.ofReal_div,Complex.ofReal_one,one_pow,div_one]
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul,map_one,
      smul_smul,smul_smul]
    congr 1
    field_simp [hn]
  · simp [actualPathChoiceKey,actualPathAux851,assignedTrueKernel]

/-- On one actual matching record, the list of input kernels
is mapped termwise. No equality of a full signed sum is used. -/
theorem actualOldChosenValidProductWeight432
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (h:ℝ)(hh:0<h)(d:∀i,SlotChoice (O:=O)(P:=P) i)
    (hv:actualJoinedDecorationValid432 (Function.Embedding.refl (Fin n))
      (fun i=>generatedSlotDecoration i (d i))):
    (h:ℂ)^n • actualOrderedProduct n (fun i=>assignedTrueKernel a c target h i (d i))=
      actualExteriorLetterWeightMap (h:ℂ)
        (actualOrderedProduct n (fun i=>assignedTrueKernel a c target 1 i (d i))) :=by
  classical
  let w:=List.finRange n
  let aux:=fun i:Fin n=>(actualPathAux851 h (actualPathChoiceKey (d i)):ℂ)
  let V:=fun t:ℝ=>fun i:Fin n=>assignedTrueKernel a c target t i (d i)
  have hAux:(w.map aux).prod=1:=by
    rw [←List.prod_toFinset _ (List.nodup_finRange n)]
    have hu:w.toFinset=(Finset.univ:Finset (Fin n)):=by ext i;simp [w]
    rw [hu]
    have hR:=actualMatchingAuxOnly851 (Function.Embedding.refl (Fin n))
      (fun i=>actualPathChoiceKey (d i)) h hh.ne' hv
    exact_mod_cast hR
  calc
    _=(w.map (fun i=>(h:ℂ) • V h i)).prod:=by
      rw [actualOldListSmulProducts432,actualOrderedProductFinRange]
      simp [w,V]
    _=(w.map (fun i=>aux i • actualExteriorLetterWeightMap (h:ℂ) (V 1 i))).prod:=by
      apply congrArg List.prod
      apply List.map_congr_left
      intro i _
      exact actualOldChosenSlotWeight432 a c target h hh i (d i)
    _=actualExteriorLetterWeightMap (h:ℂ) (actualOrderedProduct n (V 1)):=by
      rw [actualOldListSmulProducts432,hAux,one_smul,actualOrderedProductFinRange,map_list_prod]
      simp [w,List.map_map,Function.comp_def]

/-- Every one actual Wick record term, including the mismatch
zero case, has this exact physical output-basis scaling. -/
theorem actualOldChosenRecordReadWeight432
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (h:ℝ)(hh:0<h)(out:Finset Out)(t:WickRecord (Fin n))
    (ht:t∈actualOrderedRecordRoster n)(d:∀i,SlotChoice (O:=O)(P:=P) i):
    (h:ℂ)^n*actualRecordPathRead a c target h out t d=
      (h:ℂ)^out.card*actualRecordPathRead a c target 1 out t d:=by
  classical
  by_cases hm:generatedMatch t d
  · have ht':t∈actualWickRecords (List.finRange n):=by simpa [actualOrderedRecordRoster] using ht
    have hv:=actualWickGeneratedValidDecoration (Function.Embedding.refl (Fin n))
      (List.finRange n) (List.nodup_finRange n) (actualFinRangeSorted n) t ht'
    rw [show actualRecordDecoration (Function.Embedding.refl (Fin n)) t.pairs=
      fun i=>generatedSlotDecoration i (d i) from funext hm] at hv
    unfold actualRecordPathRead markedSlotValue
    simp only [hm,if_true]
    have hw:=actualOldChosenValidProductWeight432 a c target h hh d hv
    have he: (h:ℂ)^n • (t.sign • actualOrderedProduct n
        (fun i=>assignedTrueKernel a c target h i (d i)))=
      actualExteriorLetterWeightMap (h:ℂ) (t.sign • actualOrderedProduct n
        (fun i=>assignedTrueKernel a c target 1 i (d i))):=by
      rw [smul_comm,hw,map_smul]
    have hc:=congrArg (actualOutputCoefficient out) he
    simpa only [map_smul,smul_eq_mul,actualExteriorLetterWeightCoeff] using hc
  · rw [actualRecordPathMismatchZero a c target h out t d hm,
      actualRecordPathMismatchZero a c target 1 out t d hm,mul_zero,mul_zero]

theorem actualOldChosenPayloadWeight432
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (h:ℝ)(hh:0<h)(out:Finset Out)(d:∀i,SlotChoice (O:=O)(P:=P) i):
    (h:ℂ)^n*generatedActualPayload a c target h out d=
      (h:ℂ)^out.card*generatedActualPayload a c target 1 out d:=by
  unfold generatedActualPayload
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  exact actualOldChosenRecordReadWeight432 a c target h hh out t ht d

/-- Whole single-assignment vector form, still before any
summation over structural assignment labels. -/
theorem actualOldChartGeneratedVectorWeight432 {Chart:Type}
    (a:Chart→∀i,O i→ℂ)(c:Chart→∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (z:Chart)(h:ℝ)(hh:0<h)(d:∀i,SlotChoice (O:=O)(P:=P) i):
    (h:ℂ)^n • actualChartGeneratedVector432 a c target h z d=
      actualExteriorLetterWeightMap (h:ℂ) (actualChartGeneratedVector432 a c target 1 z d):=by
  apply (actualOutputBasis (O:=Out)).repr.injective
  ext out
  change actualOutputCoefficient out _=actualOutputCoefficient out _
  rw [map_smul,smul_eq_mul,actualExteriorLetterWeightCoeff,
    actualChartGeneratedVector_coeff432,actualChartGeneratedVector_coeff432]
  exact actualOldChosenPayloadWeight432 (a z) (c z) target h hh out d

end
end XuGap.ActualWickGeneratedBase851
