import ActualOldReverseLikelihoodOwnerRoster432

/-! Exact local likelihood read agreement derived from every
actual complete possible branch query. The site failure
denominator reads ALL eligible alternatives, including
negative answers; bond uses the one same true sampled
site tuple/branch guard and actual fixed smoothing decoder.
Does not claim arbitrary predicates have geometry.
Source-only. -/
namespace XuGap
open scoped BigOperators
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{S:Type*}
variable {A B Box:Type*}[Fintype A][Nonempty A][Fintype B][Nonempty B]
  [Fintype Box][Nonempty Box]

/-- Same exact site likelihood under actual complete branch
and eligible-population reads, with the same numbered tag.
No inference from the chosen tag's own eligibility alone. -/
theorem actualOldSiteRelativeLikelihood_read_eq432
    (ok:S→Config n→Site m→Prop)(eligible:S→Config n→Site m→A→Prop)
    (x x':S)(U V:Config n)(p:Site m)(a:A)
    (hOK:ok x U p↔ok x' V p)
    (hElig:∀i:A,eligible x U p i↔eligible x' V p i):
    actualOldSiteRelativeLikelihood432 ok eligible x U p a=
      actualOldSiteRelativeLikelihood432 ok eligible x' V p a:=by
  classical
  unfold actualOldSiteRelativeLikelihood432 actualOldSiteBranchWeight432
  have hE:(Finset.univ.filter (fun i:A=>eligible x U p i))=
      Finset.univ.filter (fun i:A=>eligible x' V p i):=by
    ext i
    simp [hElig i]
  by_cases h:ok x U p
  · simp [h,hOK.mp h]
  · have h':¬ok x' V p:=fun hh=>h (hOK.mpr hh)
    simp only [h,h',if_false,originalEligibleWeight944]
    rw [hE]
    simp [hElig a]

variable (JN:ℕ)

/-- Bond likelihood on the same actual physical connector
label, after entire endpoint branch/selected-frame read
agreement implies the true minimizing test agrees. Smoothing
decoder must be the same literal original physical sample
roster (not independent frames or an altered tag law). -/
theorem actualOldBondRelativeLikelihood_read_eq432
    (ok:S→Config n→(Site m→A)→Link m→Prop)
    (decode:Link m→(Fin JN→Box)→B)
    (x x':S)(U V:Config n)(a a':Site m→A)(e:Link m)(b:B)
    (hOK:ok x U a e↔ok x' V a' e):
    actualOldBondRelativeLikelihood432 JN ok decode x U a e b=
      actualOldBondRelativeLikelihood432 JN ok decode x' V a' e b:=by
  classical
  unfold actualOldBondRelativeLikelihood432 actualOldBondBranchWeight432
  by_cases h:ok x U a e
  · simp [h,hOK.mp h]
  · have h':¬ok x' V a' e:=fun hh=>h (hOK.mpr hh)
    simp [h,h']

end
end XuGap
