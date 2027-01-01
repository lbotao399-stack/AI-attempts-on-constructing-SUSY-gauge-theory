import ActualFirstProtectedConnectorSmooth432
import ActualFirstStationaryConnectorTangent432

/-! At true flat normalized mean M(0)=I, the scalar normalization
does not change the derivative of the actual real native iPauli
coefficient. This is an exact derivative identity for the actual
mean, not a second normalization or stationary K1 guess. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators

theorem actualFirstColorCoeffHasDerivAt432
    (F:ℝ→Mat2)(V:Mat2)(hF:HasDerivAt F V 0)(c:Fin 3):
    HasDerivAt (fun t=>colorCoeff (F t) c) (colorCoeff V c) 0:=by
  apply actualColorCoeffEntryDerivative432 F V _ c
  intro i j
  let p:Mat2→L[ℝ]ℂ:=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj i)
  exact p.hasFDerivAt.comp_hasDerivAt hF

/-- The coefficient functional is zero on identity, exact trace
normalization of native iPauli. -/
theorem actualFirstColorCoeffOne432 (c:Fin 3):
    colorCoeff (1:Mat2) c=0:=by
  unfold colorCoeff
  rw [mul_one]
  simp [traceReal,colorBasis_trace]

theorem actualFirstNormalizedLieMeanDerivative432
    (M:ℝ→Mat2)(V:Mat2)(hM:HasDerivAt M V 0)(h0:M 0=1)(c:Fin 3):
    HasDerivAt (fun t=>colorCoeff (actualFirstProtectedNormalizedMean432 (M t)) c)
      (colorCoeff V c) 0:=by
  let s:=fun t:ℝ=>(Real.sqrt ((Matrix.trace (star (M t)*M t)).re/2))⁻¹
  let g:=fun t:ℝ=>colorCoeff (M t) c
  have hg:HasDerivAt g (colorCoeff V c) 0:=actualFirstColorCoeffHasDerivAt432 M V hM c
  have hR: DifferentiableAt ℝ (fun t:ℝ=>(Matrix.trace (star (M t)*M t)).re/2) 0:=
    (actualFirstProtectedMeanRadicandSmooth432.differentiableAt (by simp)).comp 0
      hM.differentiableAt
  have hR0:(Matrix.trace (star (M 0)*M 0)).re/2=1:=by
    rw [h0]
    norm_num [Matrix.trace,Fin.sum_univ_two]
  have hs:DifferentiableAt ℝ s 0:=by
    dsimp [s]
    apply DifferentiableAt.inv
    · exact hR.sqrt (by rw [hR0]; norm_num)
    · rw [hR0]
      norm_num
  have hs0:s 0=1:=by simp [s,hR0]
  have hg0:g 0=0:=by simp [g,h0,actualFirstColorCoeffOne432]
  have hd:=hs.hasDerivAt.mul hg
  rw [hg0,hs0,mul_zero,one_mul,zero_add] at hd
  have he:(fun t=>colorCoeff (actualFirstProtectedNormalizedMean432 (M t)) c)=
      fun t=>s t*g t:=by
    funext t
    unfold actualFirstProtectedNormalizedMean432
    rw [←Complex.ofReal_inv,colorCoeff_smul]
    rfl
  rw [he]
  exact hd

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNormalizedLieMeanDerivative432
