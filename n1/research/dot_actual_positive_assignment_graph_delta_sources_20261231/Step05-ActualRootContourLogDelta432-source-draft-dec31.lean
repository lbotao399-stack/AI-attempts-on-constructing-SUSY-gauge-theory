import Step05ActualGroupedGraphRootLogCoefficientDelta432
import Mathlib.Tactic

/-! Literal original rooted compression contour: quantitative same
path-key difference with actual interval integrability and common
resolvent bound. No trace cyclic shift, no volume, no altered log. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {Read:Type}

def actualRootLogIntegrand432 {I:Type}(A:ActualRootContourPathFamily I Read)
    (lo hi:ℝ)(i:I)(p:(A.bank 0).Path i i)(t:ℝ):ℂ:=
  let ζ:=actualCompressionContourPoint lo hi t
  Complex.log ζ*Matrix.trace ((A.bank ζ).coeff i i (A.sameShape ζ i i p))*
    actualCompressionContourSpeed hi t

theorem actualRootLogIntegrandDelta432 {I:Type}
    (plus minus:ActualRootContourPathFamily I Read)
    (lo hi:ℝ)(i:I)(p:(plus.bank 0).Path i i)(q:(minus.bank 0).Path i i)
    (t K δ:ℝ)(hK:0≤K)(hδ:0≤δ)
    (hScalar:‖Complex.log (actualCompressionContourPoint lo hi t)*
      actualCompressionContourSpeed hi t‖≤K)
    (hR:let ζ:=actualCompressionContourPoint lo hi t
      ‖(plus.bank ζ).coeff i i (plus.sameShape ζ i i p)-
        (minus.bank ζ).coeff i i (minus.sameShape ζ i i q)‖≤δ):
    ‖actualRootLogIntegrand432 plus lo hi i p t-
      actualRootLogIntegrand432 minus lo hi i q t‖≤3*K*δ:=by
  let ζ:=actualCompressionContourPoint lo hi t
  let A:ActualColorBlock:=(plus.bank ζ).coeff i i (plus.sameShape ζ i i p)
  let B:ActualColorBlock:=(minus.bank ζ).coeff i i (minus.sameShape ζ i i q)
  let w:=actualCompressionContourSpeed hi t
  have he:actualRootLogIntegrand432 plus lo hi i p t-
      actualRootLogIntegrand432 minus lo hi i q t=
      (Complex.log ζ*w)*Matrix.trace (A-B):=by
    unfold actualRootLogIntegrand432
    change Complex.log ζ*Matrix.trace A*w-Complex.log ζ*Matrix.trace B*w=_
    rw [Matrix.trace_sub]
    ring
  rw [he,norm_mul]
  have htr:‖Matrix.trace (A-B)‖≤3*δ:=
    (actualColorTraceOpBound432 _).trans (mul_le_mul_of_nonneg_left hR (by norm_num))
  exact (mul_le_mul hScalar htr (norm_nonneg _) hK).trans_eq (by ring)

theorem actualRootLogPathCoeffDelta432 {I:Type}
    (plus minus:ActualRootContourPathFamily I Read)
    (lo hi:ℝ)(i:I)(p:(plus.bank 0).Path i i)(q:(minus.bank 0).Path i i)
    (K δ:ℝ)(hK:0≤K)(hδ:0≤δ)
    (hP:IntervalIntegrable (actualRootLogIntegrand432 plus lo hi i p) volume 0 1)
    (hM:IntervalIntegrable (actualRootLogIntegrand432 minus lo hi i q) volume 0 1)
    (hScalar:∀t∈uIoc (0:ℝ) 1,
      ‖Complex.log (actualCompressionContourPoint lo hi t)*
        actualCompressionContourSpeed hi t‖≤K)
    (hR:∀t∈uIoc (0:ℝ) 1,let ζ:=actualCompressionContourPoint lo hi t
      ‖(plus.bank ζ).coeff i i (plus.sameShape ζ i i p)-
        (minus.bank ζ).coeff i i (minus.sameShape ζ i i q)‖≤δ):
    ‖actualRootLogPathCoeff plus lo hi i p-
      actualRootLogPathCoeff minus lo hi i q‖≤(3/2)*K*δ:=by
  change ‖(-(1/2:ℂ))*(∫t in (0:ℝ)..1,actualRootLogIntegrand432 plus lo hi i p t)-
    (-(1/2:ℂ))*(∫t in (0:ℝ)..1,actualRootLogIntegrand432 minus lo hi i q t)‖≤_
  rw [←mul_sub,←intervalIntegral.integral_sub hP hM,norm_mul]
  have hn:‖(∫t in (0:ℝ)..1,actualRootLogIntegrand432 plus lo hi i p t-
      actualRootLogIntegrand432 minus lo hi i q t)‖≤3*K*δ:=by
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun t=>actualRootLogIntegrand432 plus lo hi i p t-
                  actualRootLogIntegrand432 minus lo hi i q t)
      (a:=0)(b:=1)(C:=3*K*δ)
      (fun t ht=>actualRootLogIntegrandDelta432 plus minus lo hi i p q t K δ hK hδ (hScalar t ht) (hR t ht))
    simpa using h
  have he:‖(-(1/2:ℂ))‖=(1/2:ℝ):=by norm_num
  rw [he]
  exact (mul_le_mul_of_nonneg_left hn (by norm_num)).trans_eq (by ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRootLogPathCoeffDelta432
