import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Packet211 normalized-column comparison in an arbitrary fixed normed
physical profile space, not necessarily Euclidean. The actual source must
supply continuous linear maps and their operator prices in its own norm.
This module neither constructs the original profile norm nor actual arrays. -/
namespace Paper
open ContinuousLinearMap
noncomputable section
variable {E H:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
  [NormedAddCommGroup H][NormedSpace ℂ H]

theorem actualPaperSameReadNormedProfileDifference432
    (P:E→L[ℂ]H)(Bf Bc:H→L[ℂ]E)(Af Ac:H→L[ℂ]H)
    (hfr:(P.comp Bf).comp Af=ContinuousLinearMap.id ℂ H)(hcl:Ac.comp (P.comp Bc)=ContinuousLinearMap.id ℂ H):
    Bf.comp Af-Bc.comp Ac=((ContinuousLinearMap.id ℂ E-(Bc.comp Ac).comp P).comp (Bf-Bc)).comp Af:=by
  have hfix:(Bc.comp Ac).comp (P.comp Bc)=Bc:=by
    rw [comp_assoc,hcl,comp_id]
  have hx:(ContinuousLinearMap.id ℂ E-(Bc.comp Ac).comp P).comp (Bf-Bc)=Bf-(Bc.comp Ac).comp (P.comp Bf):=by
    rw [sub_comp,id_comp,comp_sub,comp_assoc (Bc.comp Ac) P Bf,comp_assoc (Bc.comp Ac) P Bc,hfix]
    abel
  rw [hx,sub_comp,comp_assoc,hfr,comp_id]

theorem actualPaperSameReadNormedProfileBound432
    (P:E→L[ℂ]H)(Bf Bc:H→L[ℂ]E)(Af Ac:H→L[ℂ]H)
    (hfr:(P.comp Bf).comp Af=ContinuousLinearMap.id ℂ H)(hcl:Ac.comp (P.comp Bc)=ContinuousLinearMap.id ℂ H):
    ‖Bf.comp Af-Bc.comp Ac‖≤(1+‖Bc.comp Ac‖*‖P‖)*‖Bf-Bc‖*‖Af‖:=by
  rw [actualPaperSameReadNormedProfileDifference432 P Bf Bc Af Ac hfr hcl]
  have hI:‖ContinuousLinearMap.id ℂ E‖≤1:=norm_id_le
  have hproj:‖ContinuousLinearMap.id ℂ E-(Bc.comp Ac).comp P‖≤1+‖Bc.comp Ac‖*‖P‖:=
    (norm_sub_le _ _).trans (add_le_add hI (opNorm_comp_le _ _))
  calc
    _ ≤ ‖(ContinuousLinearMap.id ℂ E-(Bc.comp Ac).comp P).comp (Bf-Bc)‖*‖Af‖:=opNorm_comp_le _ _
    _ ≤ ‖ContinuousLinearMap.id ℂ E-(Bc.comp Ac).comp P‖*‖Bf-Bc‖*‖Af‖:=
      mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (1+‖Bc.comp Ac‖*‖P‖)*‖Bf-Bc‖*‖Af‖:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hproj (norm_nonneg _)) (norm_nonneg _)

end
end Paper
#print axioms Paper.actualPaperSameReadNormedProfileDifference432
#print axioms Paper.actualPaperSameReadNormedProfileBound432
