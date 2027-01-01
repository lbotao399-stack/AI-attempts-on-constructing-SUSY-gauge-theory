import OriginalActualOutputBadMagnitudeCoverage851
import OriginalActualNativeAdditiveAxialCurl851

/-! Original §11.1 table and §11.2 final output-flag predicate:
only evaluate Bad(V)∩X on fixed V using incident one-plaquette
reads. These reads do NOT enlarge current overlap support, but
the same actual physical links become ordinary input dependencies
if the integrated coefficient is used in the next integral.
Source only. -/
namespace XuGap.ActualFinalFlagReadRole851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualGeneratedSeedGeometry851 ActualOwnerAllFlaggedMagnitude851
 ActualOutputBadMagnitudeCoverage851
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C] {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

/-- Literal all stored positive links of the actual four-step face.
Reversed reads use the same physical link at its true predecessor. -/
def outputFaceStoredLinks (q:C):Finset (Link m):=
  {(X.cx q,X.cμ q),(advance (X.cx q) (X.cμ q),X.cν q),
   (advance (X.cx q) (X.cν q),X.cμ q),(X.cx q,X.cν q)}

def finalFlagFaces (S:Finset (NativeSite m)):Finset C:=by
  classical exact Finset.univ.filter (fun q=>¬Disjoint (outputFaceIncident X q) S)

def finalFlagStoredLinks (S:Finset (NativeSite m)):Finset (Link m):=
  (finalFlagFaces X S).biUnion (outputFaceStoredLinks X)

def finalFlagReadVertices (S:Finset (NativeSite m)):Finset (NativeSite m):=
  (finalFlagFaces X S).biUnion (outputFaceIncident X)

theorem finalFlagFaceMem (S:Finset (NativeSite m))(q:C)(x:NativeSite m)
    (hx:x∈S)(hq:x∈outputFaceIncident X q):q∈finalFlagFaces X S:=by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h=>(Finset.disjoint_left.mp h) hq hx⟩

theorem finalFlagCoarseGroupLocal
    (X':Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (q:C)(hx:X'.cx q=X.cx q)(hμ:X'.cμ q=X.cμ q)(hν:X'.cν q=X.cν q)
    (hread:∀l∈outputFaceStoredLinks X q,X'.V l=X.V l):
    X'.coarseGroup q=X.coarseGroup q:=by
  have h0:=hread (X.cx q,X.cμ q) (by simp [outputFaceStoredLinks])
  have h1:=hread (advance (X.cx q) (X.cμ q),X.cν q) (by simp [outputFaceStoredLinks])
  have h2:=hread (advance (X.cx q) (X.cν q),X.cμ q) (by simp [outputFaceStoredLinks])
  have h3:=hread (X.cx q,X.cν q) (by simp [outputFaceStoredLinks])
  unfold Input.coarseGroup plaquetteGroup
  simp only [hx,hμ,hν,h0,h1,h2,h3]

/-- Exact locality of final fixed-V Bad∩S; only the incident output
faces and their literal stored links are read. This property does
not insert those links into the current overlap relation. -/
theorem finalFlagIntersectionLocal
    (X':Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (S:Finset (NativeSite m))(htc:X'.tc=X.tc)
    (hx:∀q,X'.cx q=X.cx q)(hμ:∀q,X'.cμ q=X.cμ q)(hν:∀q,X'.cν q=X.cν q)
    (hread:∀l∈finalFlagStoredLinks X S,X'.V l=X.V l):
    actualOutputBadSites X'∩S=actualOutputBadSites X∩S:=by
  classical
  have hInc:∀q:C,outputFaceIncident X' q=outputFaceIncident X q:=by
    intro q
    simp only [outputFaceIncident,hx q,hμ q,hν q]
  have hG:∀q∈finalFlagFaces X S,X'.coarseGroup q=X.coarseGroup q:=by
    intro q hq
    apply finalFlagCoarseGroupLocal X X' q (hx q) (hμ q) (hν q)
    intro l hl
    exact hread l (Finset.mem_biUnion.mpr ⟨q,hq,hl⟩)
  ext x
  constructor
  · intro h
    obtain ⟨hb,hs⟩:=Finset.mem_inter.mp h
    obtain ⟨q,hq,hxi⟩:=Finset.mem_biUnion.mp hb
    rw [hInc q] at hxi
    have hf:=finalFlagFaceMem X S q x hs hxi
    have hch: X'.tc<chord (X'.coarseGroup q):=(Finset.mem_filter.mp hq).2
    rw [htc,hG q hf] at hch
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hch⟩,hxi⟩, hs⟩
  · intro h
    obtain ⟨hb,hs⟩:=Finset.mem_inter.mp h
    obtain ⟨q,hq,hxi⟩:=Finset.mem_biUnion.mp hb
    have hf:=finalFlagFaceMem X S q x hs hxi
    have hch:X'.tc<chord (X'.coarseGroup q):=by
      rw [htc,hG q hf]
      exact (Finset.mem_filter.mp hq).2
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hch⟩,by rwa [hInc q]⟩, hs⟩

/-- The same previous final fixed-field links, now input links at the
next ordinary scale. Include both projected endpoints under the
next actual centered parent. No independent new mask or resampling. -/
def nextOrdinaryFlagDependency {k:ℕ}[NeZero k](Lnext:ℕ)(S:Finset (NativeSite m)):
    Finset (NativeSite k):=
  (finalFlagStoredLinks X S).biUnion (fun l=>
    {nativeCenteredParent (m:=k) Lnext l.1,
     nativeCenteredParent (m:=k) Lnext (advance l.1 l.2)})

theorem nextOrdinaryFlagLinkEndpoints {k:ℕ}[NeZero k](Lnext:ℕ)(S:Finset (NativeSite m))
    (l:Link m)(hl:l∈finalFlagStoredLinks X S):
    nativeCenteredParent (m:=k) Lnext l.1∈nextOrdinaryFlagDependency X Lnext S ∧
    nativeCenteredParent (m:=k) Lnext (advance l.1 l.2)∈nextOrdinaryFlagDependency X Lnext S:=by
  classical
  constructor
  · exact Finset.mem_biUnion.mpr ⟨l,hl,by simp⟩
  · exact Finset.mem_biUnion.mpr ⟨l,hl,by simp⟩

end
end XuGap.ActualFinalFlagReadRole851
#print axioms XuGap.ActualFinalFlagReadRole851.finalFlagCoarseGroupLocal
#print axioms XuGap.ActualFinalFlagReadRole851.finalFlagIntersectionLocal
#print axioms XuGap.ActualFinalFlagReadRole851.nextOrdinaryFlagLinkEndpoints
