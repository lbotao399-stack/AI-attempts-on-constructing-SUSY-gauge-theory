import B7ActualOldOriginalPolarityGaugeConjugation432
import B7ActualOldPhysicalColorGaugeOrthogonal432
import B7ActualOldPhysicalGaugeSpinCommute432

/-! Literal original Wilson/overlap/majorana formulas in terms of their
actual primitive shift. Both old A and magnetic P have exactly these
formulas, with distinct physical shift sources. -/
noncomputable section
namespace B7ActualOldPhysicalConjugation
open XuGap.ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalColorGauge
open scoped Matrix BigOperators
variable (n:ℕ)

def wilsonHFromShift (T:Fin 4→Op n):Op n:=
  chir*(-1+∑μ:Fin 4,
    ((1-(1/2:ℂ) • (T μ+star (T μ)))+
      liftSpin (gammaSpin μ)*((1/2:ℂ) • (T μ-star (T μ)))))

def majoranaFromShift (T:Fin 4→Op n)(m:ℝ):Op n:=
  charge*((m:ℂ) • 1+((1-m:ℝ):ℂ) •
    ((1/2:ℂ) • (1+chir*polarity (wilsonHFromShift n T))))

def physicalGaugeConj (g:Site n→SU2):Op n≃ₗ[ℂ] Op n:=
  gaugeConj n (groupMatrix n 4 g) (groupMatrix n 4 (fun x=>(g x)⁻¹))
    (groupMatrix_mul_inv n 4 g) (groupMatrix_inv_mul n 4 g)

theorem physicalGaugeConj_apply (g:Site n→SU2)(A:Op n):
    physicalGaugeConj n g A=groupMatrix n 4 g*A*(groupMatrix n 4 g)ᵀ:=by
  unfold physicalGaugeConj
  rw [gaugeConj_apply,groupMatrix_inv_star,groupMatrix_star_transpose]

theorem physicalGaugeConj_liftSpin (g:Site n→SU2)(M:Matrix (Fin 4) (Fin 4) ℂ):
    physicalGaugeConj n g (liftSpin M)=liftSpin M:=by
  unfold physicalGaugeConj
  rw [gaugeConj_apply,actual_groupMatrix_liftSpin_comm,mul_assoc,groupMatrix_mul_inv,mul_one]

theorem physicalGaugeConj_one (g:Site n→SU2):physicalGaugeConj n g 1=1:=
  gaugeConj_one _ _ _ _ _
theorem physicalGaugeConj_mul (g:Site n→SU2)(A B:Op n):
    physicalGaugeConj n g (A*B)=physicalGaugeConj n g A*physicalGaugeConj n g B:=
  gaugeConj_mul _ _ _ _ _ _ _
theorem physicalGaugeConj_star (g:Site n→SU2)(A:Op n):
    physicalGaugeConj n g (star A)=star (physicalGaugeConj n g A):=
  gaugeConj_star _ _ _ _ _ (groupMatrix_inv_star n 4 g) A
theorem physicalGaugeConj_polarity (g:Site n→SU2)(A:Op n):
    physicalGaugeConj n g (polarity A)=polarity (physicalGaugeConj n g A):=
  gaugeConj_polarity _ _ _ _ _ _

theorem wilsonHFromShift_congr (g:Site n→SU2)(T:Fin 4→Op n):
    wilsonHFromShift n (fun μ=>physicalGaugeConj n g (T μ))=
      physicalGaugeConj n g (wilsonHFromShift n T):=by
  simp only [wilsonHFromShift,chir,map_add,map_sub,map_neg,map_sum,map_smul,physicalGaugeConj_mul,physicalGaugeConj_one,
    physicalGaugeConj_star,physicalGaugeConj_liftSpin]

theorem majoranaFromShift_congr (g:Site n→SU2)(T:Fin 4→Op n)(m:ℝ):
    majoranaFromShift n (fun μ=>physicalGaugeConj n g (T μ)) m=
      physicalGaugeConj n g (majoranaFromShift n T m):=by
  simp only [majoranaFromShift,charge,chir,map_add,map_smul,physicalGaugeConj_mul,physicalGaugeConj_one,
    physicalGaugeConj_liftSpin,physicalGaugeConj_polarity,wilsonHFromShift_congr]

set_option maxHeartbeats 1000000 in
theorem actualA_majoranaFromShift [NeZero n](U:Config n)(m:ℝ):
    majoranaMatrix U m=majoranaFromShift n (shift U) m:=rfl

end B7ActualOldPhysicalConjugation
#print axioms B7ActualOldPhysicalConjugation.majoranaFromShift_congr
