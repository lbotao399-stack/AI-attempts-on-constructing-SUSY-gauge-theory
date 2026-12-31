import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

/-! Original November (8.17),(8.22): literal principal two-form
metric cancellation at the full zero set of s. The analytic adjoint
box/line scalars are supplied as bStar, eiStar, ejStar, not conjugated
at inserted complex momentum. Input principal metric Hf and output
metric Hc are distinct (Hc lies inside f2* Hc f2). Analytic
nonvanishing/row/col bounds are separate primitive sources. -/
namespace XuGap.OriginalPrincipalAliasMetricCancellation851
variable {K:Type*}[Field K]

def principalA (L b bStar e eStar g:K):K:=b*bStar*e*eStar*g/L^2
def metric (gi gj h:K):K:=(gi*gj*h)⁻¹
def principalY (b bStar hf hc:K):K:=b*bStar*hc/hf

theorem principalMetricCancellation
    (L b bStar ei eiStar ej ejStar gi gj Gi Gj hf hc:K)
    (hL:L≠0)(hgi:gi≠0)(hgj:gj≠0)(hGi:Gi≠0)(hGj:Gj≠0)(hhf:hf≠0)(hhc:hc≠0):
    (L^4)⁻¹*principalY b bStar hf hc*(bStar*eiStar*ejStar)*
      metric Gi Gj hc*(b*ei*ej)=
      metric gi gj hf*principalA L b bStar ei eiStar gi*
        principalA L b bStar ej ejStar gj/(Gi*Gj):=by
  unfold principalY metric principalA
  field_simp

theorem principalMetricDivisible
    (Hf ai aj s Ri Rj Gi Gj:K)
    (hGi:Gi≠0)(hGj:Gj≠0)(hi:Gi=ai+s*Ri)(hj:Gj=aj+s*Rj):
    Hf-Hf*ai*aj/(Gi*Gj)=s*(Hf*(Ri*Gj+ai*Rj)/(Gi*Gj)):=by
  field_simp
  rw [hi,hj]
  ring1

theorem originalPrincipalMetricDifference
    (L b bStar ei eiStar ej ejStar gi gj Gi Gj hf hc s Ri Rj:K)
    (hL:L≠0)(hgi:gi≠0)(hgj:gj≠0)(hGi:Gi≠0)(hGj:Gj≠0)(hhf:hf≠0)(hhc:hc≠0)
    (hi:Gi=principalA L b bStar ei eiStar gi+s*Ri)
    (hj:Gj=principalA L b bStar ej ejStar gj+s*Rj):
    metric gi gj hf-((L^4)⁻¹*principalY b bStar hf hc*(bStar*eiStar*ejStar)*
      metric Gi Gj hc*(b*ei*ej))=
      s*(metric gi gj hf*(Ri*Gj+principalA L b bStar ei eiStar gi*Rj)/(Gi*Gj)):=by
  rw [principalMetricCancellation L b bStar ei eiStar ej ejStar gi gj Gi Gj hf hc hL hgi hgj hGi hGj hhf hhc]
  exact principalMetricDivisible _ _ _ _ _ _ _ _ hGi hGj hi hj

end XuGap.OriginalPrincipalAliasMetricCancellation851
#print axioms XuGap.OriginalPrincipalAliasMetricCancellation851.principalMetricCancellation
#print axioms XuGap.OriginalPrincipalAliasMetricCancellation851.principalMetricDivisible
#print axioms XuGap.OriginalPrincipalAliasMetricCancellation851.originalPrincipalMetricDifference
