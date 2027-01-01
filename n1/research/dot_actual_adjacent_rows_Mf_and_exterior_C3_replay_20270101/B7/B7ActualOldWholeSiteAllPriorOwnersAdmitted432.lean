import ActualOldWholeSiteTensorDecorationResolution432

/-! The original complete prior guard owner roster is NOT the
image of the numbered exterior legs. Original marked E or K
may have empty chosen exterior basis while retaining its own
physical predicates. This extends the fixed geometric
record, without introducing scalar optional ratio owners
or changing any prior/complete graph eligibility formula.
Exact original owner roster and guards remain typed. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {N M:ℕ+}{Leg Owner OPath PPath Read:Type}
  [Fintype Leg][DecidableEq Leg][DecidableEq Owner]
variable (R:ActualOldWholeSiteTensorRecord432 N.val M.val Leg Owner OPath PPath Read)

/-- The complete actual prior E/K role-owner keys. Keep
this actual owner roster even when no leg belongs to it.
Comparison leg owners may lie outside this prior roster,
and their existing whole-site admission stays unchanged. -/
structure ActualOldWholeSiteAllPriorOwners432 where
  prior : Finset Owner

namespace ActualOldWholeSiteAllPriorOwners432
variable (Q:ActualOldWholeSiteAllPriorOwners432 R)
def admitted : Prop :=
  R.admitted ∧ ∀o∈Q.prior,R.actualEligible o

theorem legAdmitted (h:Q.admitted) : R.admitted :=
  h.1

theorem priorEligible (h:Q.admitted)(o:Owner)(ho:o∈Q.prior):
    R.actualEligible o := h.2 o ho

/-- Complete owner roster remains independent of geometry's
leg enumeration. This is used only when actual original
same prior marked/owner records and same genuine eligible
predicate are proved, for example pure current ratio scalar
insertion. Not an arbitrary pAllowed equivariance theorem. -/
theorem admitted_congr
    (S:ActualOldWholeSiteTensorRecord432 N.val M.val Leg Owner OPath PPath Read)
    (P:ActualOldWholeSiteAllPriorOwners432 S)
    (hprior:Q.prior=P.prior)
    (hgeom:R.admitted↔S.admitted)
    (hguard:∀o∈Q.prior,R.actualEligible o↔S.actualEligible o):
    Q.admitted↔P.admitted:=by
  constructor
  · rintro ⟨hg,he⟩
    refine ⟨hgeom.mp hg,?_⟩
    intro o ho
    have ho' : o∈Q.prior := hprior.symm ▸ ho
    exact (hguard o ho').mp (he o ho')
  · rintro ⟨hg,he⟩
    refine ⟨hgeom.mpr hg,?_⟩
    intro o ho
    exact (hguard o ho).mpr (he o (hprior ▸ ho))
end ActualOldWholeSiteAllPriorOwners432
end
end Step17Source.Occupied.Marked
