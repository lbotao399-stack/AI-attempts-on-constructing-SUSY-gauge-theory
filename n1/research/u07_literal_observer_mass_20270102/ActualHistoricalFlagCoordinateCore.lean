import XuGap.ActualFiniteSU2OverlapU01
import XuGap.ActualU1GaugeAdmissionU01
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-! Exact historical-output versus current-input physical Bad
coordinate core on the ORIGINAL native Site/Config and
plaquetteGroup imports. Literal original coordinate/registered
face/chord bodies are namespace-isolated to avoid importing
the unavailable whole owner-source archive. No new field,
threshold, orientation, or sampling law. The actual adjacent
stage receipt must identify previous V and tc with current U
and tIn. -/
namespace U07ActualHistoricalFlagCoordinateCore
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
noncomputable section
variable {n:ℕ}[NeZero n]
abbrev NativeSite (n:ℕ):=Fin 4→ZMod n

def toNativeSite (x:Site n):NativeSite n:=
  fun μ=>((coord x μ).val:ZMod n)

def fromNativeSite (x:NativeSite n):Site n:=
  (⟨(x 0).val,ZMod.val_lt _⟩,⟨(x 1).val,ZMod.val_lt _⟩,
   ⟨(x 2).val,ZMod.val_lt _⟩,⟨(x 3).val,ZMod.val_lt _⟩)

theorem fromNativeSiteCoord (x:NativeSite n)(j:Fin 4):
    ((coord (fromNativeSite x) j).val:ZMod n)=x j:=by
  fin_cases j <;> simp [coord,fromNativeSite]

omit [NeZero n] in
theorem siteCoordInjective (x y:Site n)
    (h:∀j,((coord x j).val:ZMod n)=((coord y j).val:ZMod n)):x=y:=by
  have hv (j:Fin 4):coord x j=coord y j:=by
    apply Fin.ext
    have hb:=congrArg ZMod.val (h j)
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (coord x j).isLt,Nat.mod_eq_of_lt (coord y j).isLt] using hb
  rcases x with ⟨x0,x1,x2,x3⟩
  rcases y with ⟨y0,y1,y2,y3⟩
  have h0:x0=y0:=hv 0
  have h1:x1=y1:=hv 1
  have h2:x2=y2:=hv 2
  have h3:x3=y3:=hv 3
  simp [h0,h1,h2,h3]

theorem fromTo (x:Site n):fromNativeSite (toNativeSite x)=x:=by
  apply siteCoordInjective
  intro i
  exact fromNativeSiteCoord _ i

theorem toFrom (x:NativeSite n):toNativeSite (fromNativeSite x)=x:=by
  funext j
  exact fromNativeSiteCoord x j

theorem toNativeSiteInjective:Function.Injective (toNativeSite (n:=n)):=by
  intro x y h
  exact (fromTo x).symm.trans ((congrArg fromNativeSite h).trans (fromTo y))

abbrev HistFace (r:ℕ):={I:Finset (Fin 4)//I.card=r}
abbrev HistTwo:=HistFace 2
abbrev RegisteredFace (n:ℕ):=Site n×HistTwo

def orderedFaceAxis (I:HistTwo)(j:Fin 2):Fin 4:=
  if j=0 then I.val.min' (by
    have h:=I.property
    exact Finset.card_pos.mp (by omega))
  else I.val.max' (by
    have h:=I.property
    exact Finset.card_pos.mp (by omega))

def chord (U:SU2):ℝ:=Real.sqrt (2-traceReal (fundamental U))

def incomingFaceVertices(p:RegisteredFace n):Finset (Site n):=
  let μ:=orderedFaceAxis p.2 0
  let ν:=orderedFaceAxis p.2 1
  {p.1,advance p.1 μ,advance p.1 ν,advance (advance p.1 μ) ν}

def incomingFaceLinks(p:RegisteredFace n):Finset (Link n):=
  let μ:=orderedFaceAxis p.2 0
  let ν:=orderedFaceAxis p.2 1
  {(p.1,μ),(advance p.1 μ,ν),(advance p.1 ν,μ),(p.1,ν)}

def incomingFlagBad(U:Config n)(tIn:ℝ)(x:Site n):Bool:=by
  classical
  exact decide (∃p:RegisteredFace n,x∈incomingFaceVertices p ∧
    tIn<chord (plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)))

/-- Exact previous physical output flag incidence on the
same registered actual face, with its actual four corners. -/
def outputFaceIncident (p:RegisteredFace n):Finset (NativeSite n):=
  let μ:=orderedFaceAxis p.2 0
  let ν:=orderedFaceAxis p.2 1
  {toNativeSite p.1,toNativeSite (advance p.1 μ),toNativeSite (advance p.1 ν),
   toNativeSite (advance (advance p.1 μ) ν)}

def flaggedOutputSet (U:Config n)(tc:ℝ):Finset (RegisteredFace n):=by
  classical
  exact Finset.univ.filter fun p=>tc<chord
    (plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))

def outputBadSites (U:Config n)(tc:ℝ):Finset (NativeSite n):=by
  classical
  exact (flaggedOutputSet U tc).biUnion outputFaceIncident

theorem outputIncidentEqImage(p:RegisteredFace n):
    outputFaceIncident p=(incomingFaceVertices p).image toNativeSite:=by
  classical
  simp [outputFaceIncident,incomingFaceVertices]

theorem outputBadExactlyIncoming (U:Config n)(t:ℝ)(x:Site n):
    toNativeSite x∈outputBadSites U t↔incomingFlagBad U t x=true:=by
  classical
  unfold outputBadSites incomingFlagBad flaggedOutputSet
  rw [decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp h
    rw [outputIncidentEqImage] at hx
    obtain ⟨y,hy,he⟩:=Finset.mem_image.mp hx
    have hyx:=toNativeSiteInjective he
    subst y
    exact ⟨p,hy,(Finset.mem_filter.mp hp).2⟩
  · rintro ⟨p,hx,hp⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,?_⟩
    rw [outputIncidentEqImage]
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩

def incomingFlagCompleteReads(x:Site n):Finset (Link n):=by
  classical
  exact (Finset.univ.filter fun p:RegisteredFace n=>
    x∈incomingFaceVertices p).biUnion incomingFaceLinks

theorem incomingFlagCompleteReadEq(U V:Config n)(t:ℝ)(x:Site n)
    (h:∀e∈incomingFlagCompleteReads x,U e=V e):
    incomingFlagBad U t x=incomingFlagBad V t x:=by
  classical
  have he:∀p:RegisteredFace n,x∈incomingFaceVertices p→
      plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)=
      plaquetteGroup V p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1):=by
    intro p hp
    have hread:∀e∈incomingFaceLinks p,U e=V e:=fun e he=>
      h e (Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,he⟩)
    unfold plaquetteGroup
    rw [hread _ (by simp [incomingFaceLinks]),
      hread _ (by simp [incomingFaceLinks]),
      hread _ (by simp [incomingFaceLinks]),
      hread _ (by simp [incomingFaceLinks])]
  unfold incomingFlagBad
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨p,hp,hU⟩
    exact ⟨p,hp,by simpa [←he p hp] using hU⟩
  · rintro ⟨p,hp,hV⟩
    exact ⟨p,hp,by simpa [he p hp] using hV⟩

#print axioms fromNativeSiteCoord
#print axioms siteCoordInjective
#print axioms fromTo
#print axioms toFrom
#print axioms toNativeSiteInjective
#print axioms outputIncidentEqImage
#print axioms outputBadExactlyIncoming
#print axioms incomingFlagCompleteReadEq
end
end U07ActualHistoricalFlagCoordinateCore
