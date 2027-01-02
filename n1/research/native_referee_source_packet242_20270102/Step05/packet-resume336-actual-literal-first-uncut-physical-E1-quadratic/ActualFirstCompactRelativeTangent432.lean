import ActualFrameFlatSignedPathTangent432

/-! Actual compact relative-bond tangent for the true ordered
physical coarse link and inverse selected soft predictor. Unitary
inverse takes the real-linear matrix adjoint, so the color sign is
exactly the negative physical Lie tangent, with no fitted mismatch. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section

theorem actualFirstLieStarNeg432(v:Fin 3→ℝ):star (actualFrameLie v)=actualFrameLie (-v):=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualFrameLie,Fin.sum_univ_three,colorBasis,Matrix.star_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Complex.conj_ofReal] <;> ring

theorem actualFirstCompactInverseEntryTangent432(Q:ℝ→SU2)(v:Fin 3→ℝ)
    (hQ:∀i j,HasDerivAt (fun t=>fundamental (Q t) i j) (actualFrameLie v i j) 0)(i j:Fin 2):
    HasDerivAt (fun t=>fundamental ((Q t)⁻¹) i j) (actualFrameLie (-v) i j) 0:=by
  have h:HasDerivAt (fun t:ℝ=>Complex.conjCLE (fundamental (Q t) j i))
      (Complex.conjCLE (actualFrameLie v j i)) 0:=by
    have hh:HasFDerivAt (Complex.conjCLE:ℂ→L[ℝ]ℂ) (Complex.conjCLE:ℂ→L[ℝ]ℂ)
        (fundamental (Q 0) j i):=(Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt
    exact hh.comp_hasDerivAt 0 (hQ j i)
  simp only [Complex.conjCLE_apply] at h
  rw [←actualFirstLieStarNeg432 v]
  simp only [fund_inv,Matrix.star_apply]
  exact h

theorem actualFirstCompactRelativeEntryTangent432(U Q:ℝ→SU2)(v w:Fin 3→ℝ)
    (hU0:U 0=1)(hQ0:Q 0=1)
    (hU:∀i j,HasDerivAt (fun t=>fundamental (U t) i j) (actualFrameLie v i j) 0)
    (hQ:∀i j,HasDerivAt (fun t=>fundamental (Q t) i j) (actualFrameLie w i j) 0)(i j:Fin 2):
    HasDerivAt (fun t=>fundamental (U t*(Q t)⁻¹) i j) (actualFrameLie (v-w) i j) 0:=by
  let F:=fun t=>fundamental (U t)
  let G:=fun t=>fundamental ((Q t)⁻¹)
  have hF:F 0=1:=by simp [F,hU0,fund_one]
  have hG:G 0=1:=by simp [G,hQ0,fund_one]
  have h:=actualFrameFlatMulTangent432 F G _ _ hF hG hU (actualFirstCompactInverseEntryTangent432 Q w hQ) i j
  rw [←actualFrameLieAdd432] at h
  simp only [fund_mul,F,G,sub_eq_add_neg]
  exact h
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstLieStarNeg432
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactInverseEntryTangent432
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactRelativeEntryTangent432
