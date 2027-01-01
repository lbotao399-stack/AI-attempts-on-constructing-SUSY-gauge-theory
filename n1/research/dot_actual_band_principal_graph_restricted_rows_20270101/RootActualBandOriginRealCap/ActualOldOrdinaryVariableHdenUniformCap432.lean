import ActualOldOrdinaryVariableBandGraphBlocks432
/-! Exact actual Hden and Num absolute caps, with principal and
nonprincipal fitted symbols retained. No inverse of principal D. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex XuGap.OriginalOccupiedBandBilinearPole851
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryDotNormCap432(u v:Fin 4→ℂ)(B C:ℝ)
    (hB:∀i,‖u i‖≤B)(hC:∀i,‖v i‖≤C)(hB0:0≤B):
    ‖dot u v‖≤4*B*C:=by
  unfold dot
  apply (norm_sum_le _ _).trans
  calc
    _≤∑i:Fin 4,B*C:=Finset.sum_le_sum (fun i _=>by
      rw [norm_mul]
      exact mul_le_mul (hB i) (hC i) (norm_nonneg _) hB0)
    _=_:=by simp [nsmul_eq_mul];ring

theorem actualOldOrdinaryVariableHdenUniformCap432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)
    (BD BA BW BU Bd:ℝ)(hD0:0≤BD)(hA0:0≤BA)(hU0:0≤BU)(hd0:0≤Bd)
    (hD:‖actualOldOrdinarySpinPrincipalDLiteral432 steps p‖≤BD)
    (hA:‖actualOldOrdinarySpinPrincipalALiteral432 steps p‖≤BA)
    (hW:‖actualOldOrdinarySpinPrincipalWLiteral432 steps p‖≤BW)
    (hU:∀i,‖actualOldOrdinarySpinNonprincipalLiteral432 steps p i‖≤BU)
    (hd:∀i,‖actualOldOrdinarySpinPrincipaldLiteral432 steps p i‖≤Bd):
    ‖actualOldOrdinaryVariableSpinHden432 steps p‖≤
      BD*(1+4*BU^2)+8*BA*Bd*BU+BA^2*BW ∧
    ∀i,‖actualOldOrdinaryVariableSpinNum432 steps p i‖≤BD*BU+BA*Bd:=by
  let D:=actualOldOrdinarySpinPrincipalDLiteral432 steps p
  let A:=actualOldOrdinarySpinPrincipalALiteral432 steps p
  let W:=actualOldOrdinarySpinPrincipalWLiteral432 steps p
  let u:=actualOldOrdinarySpinNonprincipalLiteral432 steps p
  let d:=actualOldOrdinarySpinPrincipaldLiteral432 steps p
  have huu:=actualOldOrdinaryDotNormCap432 u u BU BU hU hU hU0
  have hdu:=actualOldOrdinaryDotNormCap432 d u Bd BU hd hU hd0
  have h1:‖D*(1+dot u u)‖≤BD*(1+4*BU^2):=by
    rw [norm_mul]
    refine mul_le_mul hD ?_ (norm_nonneg _) hD0
    exact (norm_add_le _ _).trans (by rw [norm_one];nlinarith [huu])
  have h2:‖2*A*dot d u‖≤8*BA*Bd*BU:=by
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    calc
      _≤(2*BA)*(4*Bd*BU):=mul_le_mul (by gcongr) hdu (norm_nonneg _) (by positivity)
      _=_:=by ring
  have h3:‖A^2*W‖≤BA^2*BW:=by
    rw [norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) hW (norm_nonneg _) (by positivity)
  constructor
  · change ‖D*(1+dot u u)+2*A*dot d u+A^2*W‖≤_
    exact (norm_add_le _ _).trans (by linarith [norm_add_le (D*(1+dot u u)) (2*A*dot d u)])
  · intro i
    change ‖D*u i+A*d i‖≤_
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul hD (hU i) (norm_nonneg _) hD0)
      (by rw [norm_mul]; exact mul_le_mul hA (hd i) (norm_nonneg _) hA0))
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryDotNormCap432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableHdenUniformCap432
