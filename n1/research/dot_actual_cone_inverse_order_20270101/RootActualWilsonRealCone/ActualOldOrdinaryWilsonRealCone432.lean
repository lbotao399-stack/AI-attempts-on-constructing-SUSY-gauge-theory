import ActualOldOrdinaryVariableSpinPrincipalSplit432
import ActualHistoryAliasSineScale432
import Mathlib.Analysis.RCLike.Sqrt
/-! Actual old microscopic Wilson K and Ω square polynomial;
on real centered enlarged box Ω≥1 and Ω+K≥quadratic |x|².
Complex cone perturbation and history projection remain separate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryWilsonKReal432(x:Fin 4→ℝ):ℝ:=-1+∑i,(1-Real.cos (x i))

def actualOldOrdinaryWilsonOmegaSqReal432(x:Fin 4→ℝ):ℝ:=
  actualOldOrdinaryWilsonKReal432 x^2+∑i,Real.sin (x i)^2

theorem actualOldOrdinaryWilsonOmegaPolynomial432(x:Fin 4→ℝ):
    let z:=fun i:Fin 4=>1-Real.cos (x i)
    actualOldOrdinaryWilsonOmegaSqReal432 x=
      1+2*(z 0*z 1+z 0*z 2+z 0*z 3+z 1*z 2+z 1*z 3+z 2*z 3):=by
  dsimp
  unfold actualOldOrdinaryWilsonOmegaSqReal432 actualOldOrdinaryWilsonKReal432
  simp only [Fin.sum_univ_four]
  linear_combination Real.sin_sq_add_cos_sq (x 0)+Real.sin_sq_add_cos_sq (x 1)+
    Real.sin_sq_add_cos_sq (x 2)+Real.sin_sq_add_cos_sq (x 3)

theorem actualOldOrdinaryWilsonOmegaRealLower432(x:Fin 4→ℝ):
    1≤actualOldOrdinaryWilsonOmegaSqReal432 x:=by
  rw [actualOldOrdinaryWilsonOmegaPolynomial432]
  have hz:∀i:Fin 4,0≤1-Real.cos (x i):=fun i=>sub_nonneg.mpr (Real.cos_le_one _)
  linarith [mul_nonneg (hz 0) (hz 1),mul_nonneg (hz 0) (hz 2),mul_nonneg (hz 0) (hz 3),
    mul_nonneg (hz 1) (hz 2),mul_nonneg (hz 1) (hz 3),mul_nonneg (hz 2) (hz 3)]

theorem actualOldOrdinaryWilsonRealK432(x:Fin 4→ℝ):
    actualOldOrdinaryBandKLiteral432 (fun i=>(x i:ℂ))=(actualOldOrdinaryWilsonKReal432 x:ℂ):=by
  unfold actualOldOrdinaryBandKLiteral432 actualOldOrdinaryWilsonKReal432
  push_cast
  simp

theorem actualOldOrdinaryWilsonRealOmegaRe432(x:Fin 4→ℝ):
    (actualOldOrdinaryBandOmegaLiteral432 (fun i=>(x i:ℂ))).re=
      Real.sqrt (actualOldOrdinaryWilsonOmegaSqReal432 x):=by
  unfold actualOldOrdinaryBandOmegaLiteral432
  rw [actualOldOrdinaryWilsonRealK432]
  have he:((actualOldOrdinaryWilsonKReal432 x:ℂ)^2+∑i,Complex.sin (x i:ℂ)^2)=
      (actualOldOrdinaryWilsonOmegaSqReal432 x:ℂ):=by
    unfold actualOldOrdinaryWilsonOmegaSqReal432
    push_cast
    simp
  rw [he,Complex.re_sqrt_ofReal]

theorem actualOldOrdinaryWilsonRealCone432(x:Fin 4→ℝ)(hx:∀i,|x i|≤3*Real.pi/2):
    (2/(3*Real.pi)^2)*(∑i:Fin 4,(x i)^2)≤
      (actualOldOrdinaryBandOmegaLiteral432 (fun i=>(x i:ℂ))+
        actualOldOrdinaryBandKLiteral432 (fun i=>(x i:ℂ))).re:=by
  have hΩ:1≤Real.sqrt (actualOldOrdinaryWilsonOmegaSqReal432 x):=by
    simpa using Real.sqrt_le_sqrt (actualOldOrdinaryWilsonOmegaRealLower432 x)
  rw [Complex.add_re,actualOldOrdinaryWilsonRealOmegaRe432,actualOldOrdinaryWilsonRealK432,
    Complex.ofReal_re]
  unfold actualOldOrdinaryWilsonKReal432
  calc
    _=∑i:Fin 4,(2/(3*Real.pi)^2)*(x i)^2:=by rw [Finset.mul_sum]
    _≤∑i:Fin 4,(1-Real.cos (x i)):=by
      apply Finset.sum_le_sum;intro i _
      have hs:=pow_le_pow_left₀ (by positivity :0≤|x i|/(3*Real.pi))
        (actualHistAbsSinLinearLower432 (x i) (hx i)) 2
      rw [div_pow,sq_abs,sq_abs] at hs
      have hc:1-Real.cos (x i)=2*Real.sin (x i/2)^2:=by
        calc
          _=1-Real.cos (2*(x i/2)):=by ring_nf
          _=_:=by rw [Real.cos_two_mul']; nlinarith [Real.sin_sq_add_cos_sq (x i/2)]
      rw [hc]
      calc
        _ = 2*(x i^2/(3*Real.pi)^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
    _≤_:=by linarith
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonOmegaPolynomial432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryWilsonRealCone432
