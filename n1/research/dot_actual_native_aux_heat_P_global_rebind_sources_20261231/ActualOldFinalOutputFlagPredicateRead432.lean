import ActualChronologicalConnectedFullBank432
import OriginalActualOutputBadMagnitudeCoverage851

/-! Literal original fixed OUTPUT flag predicate of Lemma11.1.
Its own one-face endpoint read list is separate from the current
numeric/selection overlap support X. It must be retained as the
actual previous predicate read when output V becomes incoming.
Changing V below is ONLY a local evaluation-completion check,
not a new physical chart or refit. Physical application requires
the actual complete original C face roster; the theorem by itself
does not prove arbitrary Input.C enumerates all physical faces. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOutputBadMagnitudeCoverage851 XuGap.ActualOwnerAllFlaggedMagnitude851
  XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
  {n m:ℕ}[NeZero n][NeZero m]
variable (R:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))

/-- Every actual output plaquette incident to the fixed X,
not just the bad ones. The actual final predicate needs both
positive and negative flag answers on this roster. -/
def actualOldFinalFlagFaces432 (X:Finset (NativeSite m)):Finset C:=
  Finset.univ.filter (fun q=>∃s∈X,s∈outputFaceIncident R q)

def actualOldFinalFlagFaceLinks432 (q:C):Finset (Link m):=
  {(R.cx q,R.cμ q),(advance (R.cx q) (R.cμ q),R.cν q),
   (advance (R.cx q) (R.cν q),R.cμ q),(R.cx q,R.cν q)}

/-- 'Only' names this evaluation role, not a set subtraction.
If a physical key also has a numerical/selection read role,
its separately registered occurrence remains in X/Used. -/
def actualOldFinalFlagOnlyReads432 (X:Finset (NativeSite m)):Finset (Link m):=
  (actualOldFinalFlagFaces432 R X).biUnion (actualOldFinalFlagFaceLinks432 R)

/-- Complete fixed-output read determines the same actual
physical restricted Bad set. All four native positive stored
links of each incident face are read, inverses in the
plaquetteGroup are identical on the completion. -/
theorem actualOldFinalFlagOnlyReads_local432
    (X:Finset (NativeSite m))(V':Config m)
    (hV:∀e∈actualOldFinalFlagOnlyReads432 R X,V' e=R.V e):
    actualOutputBadSites ({R with V:=V'}:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))∩X=
      actualOutputBadSites R∩X:=by
  classical
  let R':Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K):={R with V:=V'}
  have hface:∀q∈actualOldFinalFlagFaces432 R X,R'.coarseGroup q=R.coarseGroup q:=by
    intro q hq
    have hread:∀e∈actualOldFinalFlagFaceLinks432 R q,V' e=R.V e:=by
      intro e he
      exact hV e (Finset.mem_biUnion.mpr ⟨q,hq,he⟩)
    unfold Input.coarseGroup plaquetteGroup
    change V' (R.cx q,R.cμ q)*V' (advance (R.cx q) (R.cμ q),R.cν q)*
      (V' (advance (R.cx q) (R.cν q),R.cμ q))⁻¹*(V' (R.cx q,R.cν q))⁻¹=_
    rw [hread _ (by simp [actualOldFinalFlagFaceLinks432]),
      hread _ (by simp [actualOldFinalFlagFaceLinks432]),
      hread _ (by simp [actualOldFinalFlagFaceLinks432]),
      hread _ (by simp [actualOldFinalFlagFaceLinks432])]
  have hflag:∀q∈actualOldFinalFlagFaces432 R X,
      q∈flaggedOutputSet R' Finset.univ↔q∈flaggedOutputSet R Finset.univ:=by
    intro q hq
    simp [flaggedOutputSet,hface q hq,R']
  change actualOutputBadSites R'∩X=actualOutputBadSites R∩X
  ext s
  constructor
  · intro hs
    obtain ⟨hb,hX⟩:=Finset.mem_inter.mp hs
    obtain ⟨q,hq,hsq⟩:=Finset.mem_biUnion.mp hb
    have hqall:q∈actualOldFinalFlagFaces432 R X:=Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,⟨s,hX,hsq⟩⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨q,(hflag q hqall).mp hq,hsq⟩,hX⟩
  · intro hs
    obtain ⟨hb,hX⟩:=Finset.mem_inter.mp hs
    obtain ⟨q,hq,hsq⟩:=Finset.mem_biUnion.mp hb
    have hqall:q∈actualOldFinalFlagFaces432 R X:=Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,⟨s,hX,hsq⟩⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨q,(hflag q hqall).mpr hq,hsq⟩,hX⟩

variable {ExtLabel Out:Type}[Fintype ExtLabel][LinearOrder ExtLabel]
  [Fintype Out][LinearOrder Out]

/-- The original final fixed-output condition applied ONCE to
the actual completed activity, without altering its numerical
overlap X, recorded D or ordered markedInput groups. The
computed fixed-output reads above are not a current raw/Used
query; an application carries them into its emitted next
incoming coefficient predicate. -/
def actualOldFinalOutputFlagGuard432
    (a:ActualIntegratedFullActivity (Site:=NativeSite m)(ExtLabel:=ExtLabel)(Out:=Out)):
    ActualIntegratedFullActivity (Site:=NativeSite m)(ExtLabel:=ExtLabel)(Out:=Out):=
  {a with value:=if actualOutputBadSites R∩a.X=a.D then a.value else 0}

theorem actualOldFinalOutputFlagGuard_support432
    (a:ActualIntegratedFullActivity (Site:=NativeSite m)(ExtLabel:=ExtLabel)(Out:=Out)):
    (actualOldFinalOutputFlagGuard432 R a).X=a.X∧
    (actualOldFinalOutputFlagGuard432 R a).D=a.D∧
    (actualOldFinalOutputFlagGuard432 R a).markedInput=a.markedInput:=by
  exact ⟨rfl,rfl,rfl⟩

theorem actualOldFinalOutputFlagGuard_value432
    (a:ActualIntegratedFullActivity (Site:=NativeSite m)(ExtLabel:=ExtLabel)(Out:=Out))
    (h:actualOutputBadSites R∩a.X=a.D):
    (actualOldFinalOutputFlagGuard432 R a).value=a.value:=by
  simp [actualOldFinalOutputFlagGuard432,h]

theorem actualOldFinalOutputFlagGuard_zero432
    (a:ActualIntegratedFullActivity (Site:=NativeSite m)(ExtLabel:=ExtLabel)(Out:=Out))
    (h:actualOutputBadSites R∩a.X≠a.D):
    (actualOldFinalOutputFlagGuard432 R a).value=0:=by
  simp [actualOldFinalOutputFlagGuard432,h]

end
end Step17Source.Occupied.Marked
