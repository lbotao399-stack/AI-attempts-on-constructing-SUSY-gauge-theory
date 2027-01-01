import OriginalActualOutputBadMagnitudeCoverage851
import OriginalActualStoredFaceSelectorPrice851
import OriginalActualGeneratedOwnerClosure851
import Mathlib.Tactic

/-! Literal chosen-profile fine/noise occurrences and original flagged
physical output faces. The latter map to their actual base-site flag,
whose presence is proved by existing Bad(V) incident-corner source.
No extra profile factor or recomputed test selection. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualChosenSeedSector851 XuGap.ActualOutputBadMagnitudeCoverage851
open XuGap.ActualOwnerAllFlaggedMagnitude851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
variable {F B C K:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C] {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
variable (Sf:Finset F)(Sn:Finset B)
variable (Bad:Finset (NativeSite m))

/-- Actual root roster: original selected fine/noise profile labels and
the true flagged coarse faces. Bad-site geometric roots are retained
separately by the original seed bank (not independent test factors). -/
def actualOriginalPhysicalFailRoster432:Finset (F⊕(B⊕C)):=
  Sf.disjSum (Sn.disjSum (flaggedOutputSet X Finset.univ))

abbrev ActualOriginalPhysicalFail432:=actualOriginalPhysicalFailRoster432 X Sf Sn

def actualOriginalPhysicalFailOwner432
    (hBad:Bad=actualOutputBadSites X)
    (t:ActualOriginalPhysicalFail432 X Sf Sn):actualChosenSeeds Sf Sn Bad:=by
  classical
  rcases t with ⟨t,ht⟩
  cases t with
  | inl p =>
      exact ⟨.inl p,by simpa [actualChosenSeeds,actualOriginalPhysicalFailRoster432] using ht⟩
  | inr q =>
      cases q with
      | inl b =>
          exact ⟨.inr (.inl b),by simpa [actualChosenSeeds,actualOriginalPhysicalFailRoster432] using ht⟩
      | inr q =>
          have hq:q∈flaggedOutputSet X Finset.univ:=by
            simpa [actualOriginalPhysicalFailRoster432] using ht
          have hflag:toNativeSite (X.cx q)∈Bad:=by
            rw [hBad]
            exact actualFlaggedFaceBaseInBad X q (Finset.mem_filter.mp hq).2
          exact ⟨.inr (.inr (toNativeSite (X.cx q))),by simp [actualChosenSeeds,hflag]⟩

/-- Color/direction of the SAME physical coarse-face record provides
the finite fiber witness; original fine/noise labels remain literal. -/
def actualOriginalFailFiberCode432 (t:ActualOriginalPhysicalFail432 X Sf Sn):Fin 4×Fin 4:=
  match t.val with
  | .inr (.inr q)=>(X.cμ q,X.cν q)
  | _=>(0,0)

theorem actualOriginalPhysicalFailOwnerCodeInjective432
    (hBad:Bad=actualOutputBadSites X)
    (hPhysical:Function.Injective (fun q:C=>(toNativeSite (X.cx q),X.cμ q,X.cν q))):
    Function.Injective (fun t:ActualOriginalPhysicalFail432 X Sf Sn=>
      (actualOriginalPhysicalFailOwner432 X Sf Sn Bad hBad t,
       actualOriginalFailFiberCode432 X Sf Sn t)):=by
  classical
  intro a b hab
  apply Subtype.ext
  have hOwn:=congrArg (fun v=>(v.1:actualChosenSeeds Sf Sn Bad).val) hab
  have hCode:=congrArg Prod.snd hab
  rcases a with ⟨a,ha⟩
  rcases b with ⟨b,hb⟩
  cases a with
  | inl p =>
      cases b with
      | inl q => simpa [actualOriginalPhysicalFailOwner432] using hOwn
      | inr b =>
          cases b <;> simp [actualOriginalPhysicalFailOwner432] at hOwn
  | inr a =>
      cases a with
      | inl p =>
          cases b with
          | inl q => simp [actualOriginalPhysicalFailOwner432] at hOwn
          | inr b =>
              cases b with
              | inl q => simpa [actualOriginalPhysicalFailOwner432] using hOwn
              | inr q => simp [actualOriginalPhysicalFailOwner432] at hOwn
      | inr p =>
          cases b with
          | inl q => simp [actualOriginalPhysicalFailOwner432] at hOwn
          | inr b =>
              cases b with
              | inl q => simp [actualOriginalPhysicalFailOwner432] at hOwn
              | inr q =>
                  have hv:toNativeSite (X.cx p)=toNativeSite (X.cx q):=by
                    simpa [actualOriginalPhysicalFailOwner432] using hOwn
                  have hc:(X.cμ p,X.cν p)=(X.cμ q,X.cν q):=by
                    simpa [actualOriginalFailFiberCode432] using hCode
                  have hpq:p=q:=hPhysical (Prod.ext hv hc)
                  simp [hpq]

/-- At most 16 actual stored orientations per base site. This is a
geometric incidence bound; it does not change selected test or law. -/
theorem actualOriginalPhysicalFailFiberCard432
    (hBad:Bad=actualOutputBadSites X)
    (hPhysical:Function.Injective (fun q:C=>(toNativeSite (X.cx q),X.cμ q,X.cν q)))
    (s:actualChosenSeeds Sf Sn Bad):
    (Finset.univ.filter (fun t:ActualOriginalPhysicalFail432 X Sf Sn=>
      actualOriginalPhysicalFailOwner432 X Sf Sn Bad hBad t=s)).card≤16:=by
  classical
  let T:=Finset.univ.filter (fun t:ActualOriginalPhysicalFail432 X Sf Sn=>
    actualOriginalPhysicalFailOwner432 X Sf Sn Bad hBad t=s)
  let enc:T→Fin 4×Fin 4:=fun t=>actualOriginalFailFiberCode432 X Sf Sn t.1
  have hinj:Function.Injective enc:=by
    intro a b h
    apply Subtype.ext
    apply actualOriginalPhysicalFailOwnerCodeInjective432 X Sf Sn Bad hBad hPhysical
    exact Prod.ext ((Finset.mem_filter.mp a.2).2.trans (Finset.mem_filter.mp b.2).2.symm) h
  have hc:=Fintype.card_le_of_injective enc hinj
  simpa [T] using hc


/-- Literal stored physical coarse-face embedding supplies the same
native base+two orientation map. -/
theorem actualOriginalPhysicalFaceRosterInjective432
    (face:C↪XuGap.ActualStoredFaceSelectorPrice851.StoredFace (n:=m))
    (hBase:∀q,X.cx q=(face q).1)
    (hMu:∀q,X.cμ q=(face q).2.1)
    (hNu:∀q,X.cν q=(face q).2.2):
    Function.Injective (fun q:C=>(toNativeSite (X.cx q),X.cμ q,X.cν q)):=by
  intro p q h
  apply face.injective
  apply XuGap.ActualStoredFaceSelectorPrice851.faceInjective
  have he:(fun x:XuGap.ActualFiniteSU2OverlapU01.Site m=>
      toNativeSite x)=XuGap.ActualStoredFaceSelectorPrice851.anchor (n:=m):=by
    funext x j
    rfl
  simpa [hBase,hMu,hNu,he,
    XuGap.ActualStoredFaceSelectorPrice851.actualFaceAnchor,
    XuGap.ActualStoredFaceSelectorPrice851.actualFaceOrient] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOriginalPhysicalFailFiberCard432
