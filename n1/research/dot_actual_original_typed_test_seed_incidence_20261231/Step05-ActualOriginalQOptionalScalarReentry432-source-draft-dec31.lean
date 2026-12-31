import ActualLemma11PhysicalSeedFlagsAndKIncidence432
import ActualFirstOptionalVariantRootSelection432
import Mathlib.Tactic

/-! Literal original (11.1) q_x(U)=1{x not in Bad(U)}.
Eligibility is complement of ACTUAL original selected K supports,
not complement of current enlarged support nor of B seed halos.
Every incident physical face is a read even when q suppressed.
The original H300 status/protector remain separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualChosenSeedSector851 XuGap.ActualNativeCurvatureChord851
variable {F B C K KLabel:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
  {n m:ℕ}[NeZero n][NeZero m]

def actualOriginalQIncidentFaceRoster432
    (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (x:NativeSite n):Finset F:=by
  classical
  exact Finset.univ.filter fun p=>x∈actualOriginalFineFaceIncident X p

def actualOriginalQValue432
    (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (x:NativeSite n):ℂ:=by
  classical
  exact if x∈actualOriginalFineBadSites X then 0 else 1

def actualOriginalQEligible432
    (selectedK:Finset KLabel)(originalSupport:KLabel→Finset (NativeSite n))
    (x:NativeSite n):Prop:=x∉selectedK.biUnion originalSupport

/-- Complete incident-face test roster determines q exactly. This
compares the physical chord values at the same actual face shape,
not a new field distribution or a truncated endpoint test. -/
theorem actualOriginalQValue_readAgreement432
    (X X':Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (x:NativeSite n)
    (hShape:∀p,actualOriginalFineFaceIncident X p=actualOriginalFineFaceIncident X' p)
    (ht:X.t=X'.t)
    (hRead:∀p∈actualOriginalQIncidentFaceRoster432 X x,
      chord (X.fineGroup p)=chord (X'.fineGroup p)):
    actualOriginalQValue432 X x=actualOriginalQValue432 X' x:=by
  classical
  have hflag:x∈actualOriginalFineBadSites X ↔ x∈actualOriginalFineBadSites X':=by
    unfold actualOriginalFineBadSites actualOriginalStrongFineFace
    constructor
    · intro h
      obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp h
      have hp':p∈actualOriginalQIncidentFaceRoster432 X x:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [←ht,←hRead p hp'];exact (Finset.mem_filter.mp hp).2⟩,
        hShape p ▸ hx⟩
    · intro h
      obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp h
      have hx':x∈actualOriginalFineFaceIncident X p:=(hShape p).symm ▸ hx
      have hp':p∈actualOriginalQIncidentFaceRoster432 X x:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx'⟩
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [ht,hRead p hp'];exact (Finset.mem_filter.mp hp).2⟩,hx'⟩
  simp [actualOriginalQValue432,hflag]

/-- Selected q optional default is exact value-minus-one times
full actual hard protector, only outside actual K original supports
and H300. Its separate true query record must be retained even if
required or suppressed by K. -/
def actualOriginalQOptionalScalar432 {Z:Type*}
    (X:Z→Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (selectedK:Finset KLabel)(originalSupport:KLabel→Finset (NativeSite n))
    (required:NativeSite n→Prop)(protector:Z→NativeSite n→ℂ)
    (z:Z)(x:NativeSite n):ℂ:=by
  classical
  exact if actualOriginalQEligible432 selectedK originalSupport x ∧ ¬required x
    then actualFirstOptionalDefault432 (actualOriginalQValue432 (X z) x) (protector z x)
    else 0

theorem actualOriginalQOptionalSuppressed432 {Z:Type*}
    (X:Z→Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (selectedK:Finset KLabel)(originalSupport:KLabel→Finset (NativeSite n))
    (required:NativeSite n→Prop)(protector:Z→NativeSite n→ℂ)
    (z:Z)(x:NativeSite n)(h:x∈selectedK.biUnion originalSupport):
    actualOriginalQOptionalScalar432 X selectedK originalSupport required protector z x=0:=by
  simp [actualOriginalQOptionalScalar432,actualOriginalQEligible432,h]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOriginalQValue_readAgreement432
