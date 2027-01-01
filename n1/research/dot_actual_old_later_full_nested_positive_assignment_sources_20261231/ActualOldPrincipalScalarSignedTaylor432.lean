import ActualOldPrincipalScalarWardPowerLedger432
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Actual old scalar regular signed Taylor read in the ORIGINAL
physical fine raw link chart, using actual iterated derivative.
The concrete true stationary response split and gauge Ward
zeros from (13.12) are named receipts; this finite power ledger
then prices the complete signed Taylor components, not an
individual path or a chart-uniform unsigned cancellation. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

abbrev ActualOldScalarLinkDirection432 (n:ℕ):Type:=
  Link n×Fin 3→ℝ

/-- The true degree-d normalized Taylor read of the same complete
invariant regular scalar F. The three parts of each tested actual
stationary response are stored as actual fine link directions. -/
def actualOldScalarPhysicalTaylorJet432 {d:ℕ}
    (F:ActualOldScalarLinkDirection432 n→ℂ)
    (S:Fin d→ActualOldScalarResponsePart432→ActualOldScalarLinkDirection432 n)
    (q:Fin d→ActualOldScalarResponsePart432):ℂ:=
  (1/(d.factorial:ℂ))*iteratedFDeriv ℝ d F 0 (fun i=>S i (q i))

def actualOldScalarPrincipalTaylorSum432 {d:ℕ}
    (F:ActualOldScalarLinkDirection432 n→ℂ)
    (S:Fin d→ActualOldScalarResponsePart432→ActualOldScalarLinkDirection432 n)
    (λ:ℝ):ℂ:=
  ∑q:Fin d→ActualOldScalarResponsePart432,
    (λ:ℂ)^actualOldScalarResponsePower432 q*actualOldScalarPhysicalTaylorJet432 F S q

/-- The original actual degree-2,3,4 cancellation enters BEFORE
positive summation, through literal physical Ward zero tests
on the complete signed F, not on separately labelled paths. -/
def actualOldScalarPrincipalWardTest432 {d:ℕ}
    (q:Fin d→ActualOldScalarResponsePart432):Prop:=
  if h:d=2 then actualOldScalarHessianWard432 (h ▸ q)
  else if h:d=3 then actualOldScalarCubicWard432 (h ▸ q)
  else if h:d=4 then actualOldScalarQuarticWard432 (h ▸ q)
  else False

theorem actualOldScalarPrincipalPhysicalPower432 {d:ℕ}
    (q:Fin d→ActualOldScalarResponsePart432)(hd:2≤d)
    (h:¬actualOldScalarPrincipalWardTest432 q):
    5≤actualOldScalarResponsePower432 q:=by
  by_cases h2:d=2
  · subst d
    exact actualOldScalarHessianPower432 q (by simpa [actualOldScalarPrincipalWardTest432] using h)
  by_cases h3:d=3
  · subst d
    exact actualOldScalarCubicPower432 q (by simpa [actualOldScalarPrincipalWardTest432] using h)
  by_cases h4:d=4
  · subst d
    exact actualOldScalarQuarticPower432 q (by simpa [actualOldScalarPrincipalWardTest432] using h)
  exact actualOldScalarHigherPower432 q (by omega)

/-- Exact original leading Taylor power estimate, with the actual
derivative norms on its true response parts. The normalization
is 1/L and d is fixed before choosing L. No independent hCost
or changing root count enters this bound. -/
theorem actualOldScalarPrincipalTaylorSum_bound432 {d:ℕ}
    (F:ActualOldScalarLinkDirection432 n→ℂ)
    (S:Fin d→ActualOldScalarResponsePart432→ActualOldScalarLinkDirection432 n)
    (hd:2≤d)(λ:ℝ)(hλ:0≤λ)(hλ1:λ≤1)
    (hWard:∀q:Fin d→ActualOldScalarResponsePart432,
      actualOldScalarPrincipalWardTest432 q→actualOldScalarPhysicalTaylorJet432 F S q=0):
    ‖actualOldScalarPrincipalTaylorSum432 F S λ‖≤
      λ^5*∑q:Fin d→ActualOldScalarResponsePart432,‖actualOldScalarPhysicalTaylorJet432 F S q‖:=by
  unfold actualOldScalarPrincipalTaylorSum432
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  apply actualOldScalarPrincipalWeightedTerm432 q _ _
    λ hλ hλ1 (le_refl _)
  by_cases hw:actualOldScalarPrincipalWardTest432 q
  · exact Or.inl (hWard q hw)
  · exact Or.inr (actualOldScalarPrincipalPhysicalPower432 q hd hw)

end
end Step17Source.Occupied.Marked
