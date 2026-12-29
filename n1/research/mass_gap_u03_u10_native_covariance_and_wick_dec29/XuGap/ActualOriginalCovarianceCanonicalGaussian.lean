import XuGap.ActualOriginalCovarianceRootFloor
import XuGap.OriginalMarkedGaussianChange944
import XuGap.OriginalMarkedGaussianPhysical944
namespace XuGap
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {n:Type} [Fintype n] [DecidableEq n]
/-- The exact normalized actual no-hole marginal pulled back by ITS
canonical covariance root. The denominator and Jacobian are literal.
A second actual marginal can use precisely this SAME standard integration
variable and compare its physical read, with no fitted Gaussian law. -/
theorem actualCovarianceCanonicalGaussian (C Q:Matrix n n ℝ)
    (hC:C.PosSemidef)(hQ:Q*C=1)(F:(n→ℝ)→ℝ)(hF:Measurable F):
    (∫ x:n→ℝ,F x*Real.exp (-originalRealQuadratic944 Q x/2))/
       (∫ x:n→ℝ,Real.exp (-originalRealQuadratic944 Q x/2))=
    (∫ z:n→ℝ,F (hC.sqrt.mulVec z)*Real.exp (-(∑ i,(z i)^2)/2))/
       (∫ z:n→ℝ,Real.exp (-(∑ i,(z i)^2)/2)):=by
  obtain ⟨hD,hW⟩:=actualCovarianceCanonicalWhitening C Q hC hQ
  let f:=fun x:n→ℝ=>F x*Real.exp (-originalRealQuadratic944 Q x/2)
  let g:=fun x:n→ℝ=>Real.exp (-originalRealQuadratic944 Q x/2)
  have hgm:Measurable g:=((originalRealQuadraticMeas944 Q).neg.div_const _).exp
  have hfm:Measurable f:=hF.mul hgm
  change (∫ x,f x)/(∫ x,g x)=_
  rw [←originalCommonGaussianRatio944 hC.sqrt hD f g hfm.stronglyMeasurable hgm.stronglyMeasurable]
  have hW':star hC.sqrt*Q*hC.sqrt=1:=by simpa using hW
  have he(z:n→ℝ):originalRealQuadratic944 Q (hC.sqrt.toLin' z)=∑ i,(z i)^2:=by
    rw [originalRealQuadraticCongr944,hW',←Matrix.diagonal_one,originalRealQuadraticDiagonal944]
    simp
  have he'(z:n→ℝ):originalRealQuadratic944 Q (hC.sqrt.mulVec z)=∑ i,(z i)^2:=by simpa [Matrix.toLin'_apply] using he z
  simp [f,g,he',Matrix.toLin'_apply]
#print axioms actualCovarianceCanonicalGaussian
end
end XuGap
