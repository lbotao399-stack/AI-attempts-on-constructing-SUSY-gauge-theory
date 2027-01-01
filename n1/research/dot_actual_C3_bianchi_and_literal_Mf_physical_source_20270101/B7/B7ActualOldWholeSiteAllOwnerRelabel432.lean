import B7ActualOldWholeSiteAllPriorOwnersAdmitted432
import ActualOldWholeSiteTensorRelabelAdmitted432

/-! Simultaneous whole tensor ordinal relabeling transports
all original geometric leg/owner/read/profile records.
The complete prior E/K guard roster stays literal,
including owners with no surviving exterior legs.
Source-only. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {N M:ℕ+}{Leg Leg' Owner OPath PPath Read:Type}
  [Fintype Leg][DecidableEq Leg][Fintype Leg'][DecidableEq Leg']
  [DecidableEq Owner]
variable (R:ActualOldWholeSiteTensorRecord432 N.val M.val Leg Owner OPath PPath Read)
variable (Q:ActualOldWholeSiteAllPriorOwners432 R)
variable (e:Leg≃Leg')

def actualOldWholeSiteAllPriorRelabel432:
    ActualOldWholeSiteAllPriorOwners432 (actualOldWholeSiteTensorRelabel432 R e) where
  prior:=Q.prior

theorem actualOldWholeSiteAllPriorRelabelAdmitted432:
    (actualOldWholeSiteAllPriorRelabel432 R Q e).admitted↔Q.admitted:=by
  unfold ActualOldWholeSiteAllPriorOwners432.admitted actualOldWholeSiteAllPriorRelabel432
  exact and_congr (actualOldWholeSiteTensorRelabel_admitted432 R e) Iff.rfl

/-- Entire physical read envelope includes literal guard
reads for all complete original prior owner occurrences,
even those not hit by the image of exterior legs. For a
complete potential record the read graph uses original
other-role requirements separately. -/
variable [DecidableEq Read]
def actualOldWholeSiteAllPriorReadSet432:Finset Read:=
  Q.prior.biUnion (actualOldWholeSiteTensorOwnerReadSet432 R)

theorem actualOldWholeSiteAllPriorGuardRead432(o:Owner)(ho:o∈Q.prior)
    (v:Read)(hv:v∈R.guardReads o):
    v∈actualOldWholeSiteAllPriorReadSet432 R Q:=by
  unfold actualOldWholeSiteAllPriorReadSet432
  apply Finset.mem_biUnion.mpr
  refine ⟨o,ho,?_⟩
  exact Finset.mem_union_left _ (List.mem_toFinset.mpr hv)

theorem actualOldWholeSiteAllPriorRelabelRead432:
    actualOldWholeSiteAllPriorReadSet432 (actualOldWholeSiteTensorRelabel432 R e)
      (actualOldWholeSiteAllPriorRelabel432 R Q e)=actualOldWholeSiteAllPriorReadSet432 R Q:=by
  classical
  unfold actualOldWholeSiteAllPriorReadSet432 actualOldWholeSiteAllPriorRelabel432
  simp_rw [actualOldWholeSiteTensorRelabel_ownerRead432 R e]

end
end Step17Source.Occupied.Marked
