import OriginalActualRepairLocalNet851
import OriginalActualRepairReferenceGenerated851
import Mathlib.Tactic

/-! Connect actual compact local frame net to the ordered original
cell generator. Geometric boundary extension supplies a frame
with the 2epsilon margin after lower-rank fits; the actual
first passing finite net witness is derived, not posited. -/
namespace XuGap.ActualRepairNetGenerator851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualRepairReferenceCell851
 ActualRepairReferenceSchedule851 ActualRepairReferenceGenerated851
 ActualRepairLocalNet851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
variable (C:CellComplex (n:=n) (Cell:=Cell))

def cellNet (s:Finset SU2)(c:Cell):List (Site n→SU2):=
  (localNet (vertices C c) s).toList

theorem cellNetCandidate (U:Config n)(c:Cell)(R ε:ℝ)(s:Finset SU2)
    (hnet:∀u:SU2,∃v∈s,chord (u*v⁻¹)≤ε)
    (hGeom:∃g:Site n→SU2,boundaryFit C U c g (R-2*ε)):
    ∃f∈cellNet C s c,boundaryFit C U c f R:=by
  obtain ⟨f,hf,hfit⟩:=boundaryNetExist C U c R ε s hnet hGeom
  exact ⟨f,by simpa [cellNet] using hf,hfit⟩

theorem actualNetReferenceCap (U:Config n)(a:ℝ)(R:ℕ→ℝ)(ha:∀k,a≤R k)(hR:∀k,0≤R k)
    (rank:Cell→ℕ)(s:Finset SU2)(ε:ℝ)(hnet:∀u:SU2,∃v∈s,chord (u*v⁻¹)≤ε)
    (hRank:∀ c e,e∈C.closure c → C.owns e≠c → rank (C.owns e)<rank c)
    (hGeom:∀ g:Frames n Cell,∀c,¬passes C U c a→
      (∀c',rank c'<rank c → passes C (repairedReference C U a g) c' (R (rank c')))→
      ∃f:Site n→SU2,boundaryFit C (repairedReference C U a g) c f (R (rank c)-2*ε))
    (K:ℕ)(hK:∀c,rank c<K)(η:ℝ)(hη:∀k<K,4*R k≤η)(x:Site n)(j i:Fin 4):
    chord (plaquetteGroup (generatedReference C U a R rank (cellNet C s) K) x j i)≤η:=by
  refine generatedReferenceCap C U a R ha hR rank (cellNet C s) hRank ?_ K hK η hη x j i
  intro g c hc hl
  exact cellNetCandidate C _ c _ ε s hnet (hGeom g c hc hl)

theorem actualCompactReferenceExists (U:Config n)(a:ℝ)(R:ℕ→ℝ)(ha:∀k,a≤R k)(hR:∀k,0≤R k)
    (rank:Cell→ℕ)(ε:ℝ)(he:0<ε)
    (hRank:∀ c e,e∈C.closure c → C.owns e≠c → rank (C.owns e)<rank c)
    (K:ℕ)(hK:∀c,rank c<K)(η:ℝ)(hη:∀k<K,4*R k≤η)
    (hGeom:∀ g:Frames n Cell,∀c,¬passes C U c a→
      (∀c',rank c'<rank c → passes C (repairedReference C U a g) c' (R (rank c')))→
      ∃f:Site n→SU2,boundaryFit C (repairedReference C U a g) c f (R (rank c)-2*ε)):
    ∃s:Finset SU2,∀ x j i,
      chord (plaquetteGroup (generatedReference C U a R rank (cellNet C s) K) x j i)≤η:=by
  obtain ⟨s,hs⟩:=actualCompactGroupNet ε he
  refine ⟨s,?_⟩
  intro x j i
  have hs':∀u:SU2,∃v∈s,chord (u*v⁻¹)≤ε:=by
    intro u
    obtain ⟨v,hv,hc⟩:=hs u
    exact ⟨v,hv,hc.le⟩
  exact actualNetReferenceCap C U a R ha hR rank s ε hs' hRank hGeom K hK η hη x j i

end
end XuGap.ActualRepairNetGenerator851
#print axioms XuGap.ActualRepairNetGenerator851.cellNetCandidate
#print axioms XuGap.ActualRepairNetGenerator851.actualNetReferenceCap
#print axioms XuGap.ActualRepairNetGenerator851.actualCompactReferenceExists
