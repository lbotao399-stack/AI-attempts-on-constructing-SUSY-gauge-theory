import Step05ActualFirstHeldMandatoryPhysicalPrValues432
import OriginalActualGeneratedComponentIntegrated851
import Mathlib.Tactic

/-! Original reverse likelihood retained on H1, set to 1
elsewhere BEFORE optional fine/default expansion. The
intact fine partition product is the actual suppressing
guard; no additional optional likelihood S key in this
original activity chronology. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.NativeSchwartz XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedMandatorySplit851
open scoped Classical BigOperators
variable {Y Seed F B C K A H Fr De Tag Pr Z:Type*}
  [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C]
  [Fintype K][Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)(A:=A)
  (H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))

/-- Literal original H1 required likelihood query. Full
true frame/bond read hull stays in its actual owner record. -/
def actualFirstLikelihoodRequired432(k:Tag):Prop:=
  ∃s:Seed,originalFullMandatoryNear851 G.sites G.r
    (fun _=>OriginalShortMandatoryKind851.likelihood) G.anchorsTag k s

def actualFirstLikelihoodRetained432(z:Z)(k:Tag):ℂ:=
  if actualFirstLikelihoodRequired432 G k then V.likelihood z k else 1

/-- Exact replacement before default expansion. The premise
is the original strict physical intact default implication on
the SAME raw field (supplied by complete patch weak-face
source); no conditional expectation or independent likelihood. -/
theorem actualFirstLikelihoodIntactReplacement432(z:Z)(fineProduct:ℂ)
    (hIntact:fineProduct≠0→∀k,¬actualFirstLikelihoodRequired432 G k→V.likelihood z k=1):
    fineProduct*(∏k:Tag,V.likelihood z k)=
      fineProduct*(∏k:Tag,actualFirstLikelihoodRetained432 G V z k):=by
  by_cases h:fineProduct=0
  · simp [h]
  · congr 1
    apply Finset.prod_congr rfl
    intro k hk
    by_cases hr:actualFirstLikelihoodRequired432 G k
    · simp [actualFirstLikelihoodRetained432,hr]
    · simp [actualFirstLikelihoodRetained432,hr,hIntact h k hr]

/-- Required owner product still uses actual V.likelihood,
not suppressed value or a separate forward reference. -/
theorem actualFirstLikelihoodRetainedRequired432(z:Z)(k:Tag)
    (h:actualFirstLikelihoodRequired432 G k):
    actualFirstLikelihoodRetained432 G V z k=V.likelihood z k:=by
  simp [actualFirstLikelihoodRetained432,h]

/-- Outside H1 the original selected chronology deliberately
uses literal unit before expanding defaults, not h=ell−1.
An unsuppressed alternative expansion would be different
selected activities, not the same original S key bank. -/
theorem actualFirstLikelihoodRetainedOutside432(z:Z)(k:Tag)
    (h:¬actualFirstLikelihoodRequired432 G k):
    actualFirstLikelihoodRetained432 G V z k=1:=by
  simp [actualFirstLikelihoodRetained432,h]

end Step17Source.Occupied.Marked
