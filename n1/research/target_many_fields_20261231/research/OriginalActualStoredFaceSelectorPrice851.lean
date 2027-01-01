import OriginalActualNativeFaceSelectorBall851
import OriginalActualNativeCurvatureChord851

/-! Bind the native signed sup-distance face count to the actual U01
stored finite-coordinate plaquette representation, not a distinct
unphysical Site type or arbitrary selector radii. -/
namespace XuGap.ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
variable {n:ℕ} [NeZero n]
abbrev StoredSite:=ActualFiniteSU2OverlapU01.Site n
abbrev StoredFace:=StoredSite (n:=n)×Fin 4×Fin 4

def anchor (x:StoredSite (n:=n)):Site n:=
  fun i=>((![x.1,x.2.1,x.2.2.1,x.2.2.2] i:Fin n).val:ZMod n)

omit [NeZero n] in
theorem anchorInjective : Function.Injective (anchor (n:=n)):=by
  intro x y h
  rcases x with ⟨x0,x1,x2,x3⟩
  rcases y with ⟨y0,y1,y2,y3⟩
  have h0:=congrArg (fun z:Site n=>(z 0).val) h
  have h1:=congrArg (fun z:Site n=>(z 1).val) h
  have h2:=congrArg (fun z:Site n=>(z 2).val) h
  have h3:=congrArg (fun z:Site n=>(z 3).val) h
  have e0:x0=y0:=Fin.ext (by simpa [anchor,Nat.mod_eq_of_lt x0.isLt,Nat.mod_eq_of_lt y0.isLt] using h0)
  have e1:x1=y1:=Fin.ext (by simpa [anchor,Nat.mod_eq_of_lt x1.isLt,Nat.mod_eq_of_lt y1.isLt] using h1)
  have e2:x2=y2:=Fin.ext (by simpa [anchor,Nat.mod_eq_of_lt x2.isLt,Nat.mod_eq_of_lt y2.isLt] using h2)
  have e3:x3=y3:=Fin.ext (by simpa [anchor,Nat.mod_eq_of_lt x3.isLt,Nat.mod_eq_of_lt y3.isLt] using h3)
  rw [e0,e1,e2,e3]

def actualFaceAnchor (p:StoredFace (n:=n)):Site n:=anchor p.1
def actualFaceOrient (p:StoredFace (n:=n)):Fin 4×Fin 4:=p.2

omit [NeZero n] in
theorem faceInjective : Function.Injective
    (fun p:StoredFace (n:=n)=>(actualFaceAnchor p,actualFaceOrient p)):=by
  intro p q h
  apply Prod.ext
  · exact anchorInjective (congrArg Prod.fst h)
  · exact congrArg (fun x:Site n×(Fin 4×Fin 4)=>x.2) h

def actualR (U:ActualFiniteSU2OverlapU01.Config n)(p:StoredFace (n:=n)):ℝ:=
  chord (ActualU1GaugeAdmissionU01.plaquetteGroup U p.1 p.2.1 p.2.2)

def actualD (p q:StoredFace (n:=n)):ℝ:=faceDist actualFaceAnchor p q

theorem storedFaceFailedPrice (U:ActualFiniteSU2OverlapU01.Config n)
    (t rsel:ℝ)(ht:0<t)(hs:0<rsel):
    t^2*((ActualFailedSelectorWitnessPrice851.failed t rsel actualD (actualR U)).card:ℝ)≤
       256*256*(max 1 rsel)^4*t*∑ z∈ActualFailedSelectorWitnessPrice851.strong t (actualR U),actualR U z:=by
  exact actualFailedPrice actualFaceAnchor actualFaceOrient faceInjective t rsel ht hs (actualR U)

/-- On a genuine actual restricted orientation roster, the same bound
holds using the literal same physical anchor and oriented group word;
no enumeration of unused faces or duplicate labels. -/
theorem restrictedFaceFailedPrice {F:Type}[Fintype F][DecidableEq F]
    (U:ActualFiniteSU2OverlapU01.Config n)
    (face:F↪StoredFace (n:=n))
    (t rsel:ℝ)(ht:0<t)(hs:0<rsel):
    t^2*((ActualFailedSelectorWitnessPrice851.failed t rsel
      (fun p q=>actualD (face p) (face q)) (fun p=>actualR U (face p))).card:ℝ)≤
       256*256*(max 1 rsel)^4*t*(∑ z∈ActualFailedSelectorWitnessPrice851.strong t
           (fun p=>actualR U (face p)),actualR U (face z)):=by
  exact actualFailedPrice (fun p=>actualFaceAnchor (face p)) (fun p=>actualFaceOrient (face p))
    (fun p q h=>face.injective (faceInjective h)) t rsel ht hs (fun p=>actualR U (face p))

end
end XuGap.ActualStoredFaceSelectorPrice851
#print axioms XuGap.ActualStoredFaceSelectorPrice851.anchorInjective
#print axioms XuGap.ActualStoredFaceSelectorPrice851.faceInjective
#print axioms XuGap.ActualStoredFaceSelectorPrice851.storedFaceFailedPrice
#print axioms XuGap.ActualStoredFaceSelectorPrice851.restrictedFaceFailedPrice
