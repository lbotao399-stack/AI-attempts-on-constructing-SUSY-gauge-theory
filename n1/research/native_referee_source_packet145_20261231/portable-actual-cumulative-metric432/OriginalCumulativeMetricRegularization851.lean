import OriginalPrincipalAliasMetricCancellation851
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Literal original November (8.10)-(8.13):
actual cumulative centered box multiplier b, star b*, unit line factors
e_i, star e_i*, fine q and coarse q=q_f e. The true s=M²Δ(p/M)
and Ghat_i=a_i+s R_i give the h factor with full pole cancellation.
No division by s in the final theorem. Analytic alias and nonvanishing
estimates are separate source steps. -/
namespace XuGap.OriginalPrincipalAliasMetricCancellation851
open scoped BigOperators
variable {K:Type*}[Field K]

def cumulativePrincipalA (M b bStar e eStar:K):K:=
  principalA M b bStar e eStar 1

def cumulativeDenominator (M:K)(q qStar:Fin 4→K):K:=
  M^2*(∑i,q i*qStar i)

theorem cumulativePrincipalTerm (M b bStar e eStar q qStar:K)
    (hM:M≠0)(hb:b≠0)(hbs:bStar≠0)(he:e≠0)(hes:eStar≠0):
    (q*e)*(qStar*eStar)/cumulativePrincipalA M b bStar e eStar=
      (M^2/(b*bStar))*(q*qStar):=by
  unfold cumulativePrincipalA principalA
  field_simp

theorem cumulativePrincipalSum (M b bStar:K)(e eStar q qStar:Fin 4→K)
    (hM:M≠0)(hb:b≠0)(hbs:bStar≠0)(he:∀i,e i≠0)(hes:∀i,eStar i≠0):
    (∑i,(q i*e i)*(qStar i*eStar i)/cumulativePrincipalA M b bStar (e i) (eStar i))=
      cumulativeDenominator M q qStar/(b*bStar):=by
  simp_rw [fun i=>cumulativePrincipalTerm M b bStar (e i) (eStar i) (q i) (qStar i) hM hb hbs (he i) (hes i)]
  rw [←Finset.mul_sum]
  unfold cumulativeDenominator
  ring1

theorem regularizedReciprocalTerm (x a s r G:K)(ha:a≠0)(hG:G≠0)(he:G=a+s*r):
    x/G=x/a-s*(x*r/(a*G)):=by
  field_simp
  rw [he]
  ring1

theorem originalCumulativeMetricDivisible (M b bStar:K)
    (e eStar q qStar R G:Fin 4→K)
    (hM:M≠0)(hb:b≠0)(hbs:bStar≠0)(he:∀i,e i≠0)(hes:∀i,eStar i≠0)(hG:∀i,G i≠0)
    (hSplit:∀i,G i=cumulativePrincipalA M b bStar (e i) (eStar i)+cumulativeDenominator M q qStar*R i):
    (∑i,(q i*e i)*(qStar i*eStar i)/G i)=
      cumulativeDenominator M q qStar*
       ((b*bStar)⁻¹-∑i,(q i*e i)*(qStar i*eStar i)*R i/
          (cumulativePrincipalA M b bStar (e i) (eStar i)*G i)):=by
  have ha:∀i,cumulativePrincipalA M b bStar (e i) (eStar i)≠0:=by
    intro i
    unfold cumulativePrincipalA principalA
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hbs) (he i)) (hes i)) one_ne_zero)
      (pow_ne_zero 2 hM)
  simp_rw [fun i=>regularizedReciprocalTerm ((q i*e i)*(qStar i*eStar i))
    (cumulativePrincipalA M b bStar (e i) (eStar i)) (cumulativeDenominator M q qStar)
    (R i) (G i) (ha i) (hG i) (hSplit i)]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,cumulativePrincipalSum M b bStar e eStar q qStar hM hb hbs he hes]
  ring1

end XuGap.OriginalPrincipalAliasMetricCancellation851
#print axioms XuGap.OriginalPrincipalAliasMetricCancellation851.cumulativePrincipalTerm
#print axioms XuGap.OriginalPrincipalAliasMetricCancellation851.cumulativePrincipalSum
#print axioms XuGap.OriginalPrincipalAliasMetricCancellation851.regularizedReciprocalTerm
#print axioms XuGap.OriginalPrincipalAliasMetricCancellation851.originalCumulativeMetricDivisible
