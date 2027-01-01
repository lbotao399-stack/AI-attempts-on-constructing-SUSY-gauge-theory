import ActualHistoryC3HodgeIdentity432
import ActualHistoryAliasSineScale432
import ActualHistoryRealPrincipalFactors432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
theorem actualOldFineComplementRealMomentum432 (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(hbox:∀i,|(p i).re|≤Real.pi):
    ‖p‖≤(3*Real.pi/2)*Real.sqrt (actualHistQNormSq432 p):=by
  have hsq:0≤actualHistQNormSq432 p:=by unfold actualHistQNormSq432; positivity
  have hP:0≤(3*Real.pi/2)*Real.sqrt (actualHistQNormSq432 p):=by positivity
  apply (pi_norm_le_iff_of_nonneg hP).mpr
  intro i
  have hq:‖histQ p i‖≤Real.sqrt (actualHistQNormSq432 p):=by
    apply (Real.le_sqrt (norm_nonneg _) hsq).mpr
    exact Finset.single_le_sum (f:=fun j:Fin 4=>‖histQ p j‖^2)
      (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  have hreal:(p i).im=0:=(hp i).1
  have hπ:|(p i).re|≤3*Real.pi/2:=by linarith [hbox i,Real.pi_pos]
  have hsin:=actualHistQScaleLower432 p i hπ 0 (by simp [hreal])
  simp at hsin
  have he:‖p i‖=|(p i).re|:=by
    have hi:(p i)=((p i).re:ℂ):=Complex.ext (by simp) (by simpa using hreal)
    exact (congrArg norm hi).trans (Complex.norm_real _)
  rw [he]
  have h:=hsin.trans hq
  have hm:=mul_le_mul_of_nonneg_left h (show 0≤3*Real.pi/2 by positivity)
  calc
    _=(3*Real.pi/2)*(2/(3*Real.pi)*|(p i).re|):=by field_simp [Real.pi_ne_zero]
    _≤_:=hm
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementRealMomentum432
