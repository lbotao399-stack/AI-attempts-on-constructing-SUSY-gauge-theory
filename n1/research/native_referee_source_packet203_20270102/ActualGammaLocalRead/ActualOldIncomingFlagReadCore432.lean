import ActualRegisteredPositiveFaceCore432
import OriginalActualNativeCurvatureChord851
namespace Step17Source.Occupied.HardTwo
open XuGap ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldIncomingFaceVertices432(p:RegisteredFace n):Finset (Site n):=
  let μ:=orderedFaceAxis p.2 0
  let ν:=orderedFaceAxis p.2 1
  {p.1,advance p.1 μ,advance p.1 ν,advance (advance p.1 μ) ν}

def actualOldIncomingFaceLinks432(p:RegisteredFace n):Finset (Link n):=
  let μ:=orderedFaceAxis p.2 0
  let ν:=orderedFaceAxis p.2 1
  {(p.1,μ),(advance p.1 μ,ν),(advance p.1 ν,μ),(p.1,ν)}

def actualOldIncomingFlagBad432(U:Config n)(tIn:ℝ)(x:Site n):Bool:=by
  classical
  exact decide (∃p:RegisteredFace n,x∈actualOldIncomingFaceVertices432 p ∧
    tIn<chord (plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)))
/-- Complete actual incoming q or K fine-site flag read,
every incident face including every negative answer. -/
def actualOldIncomingFlagCompleteReads432(x:Site n):Finset (Link n):=by
  classical
  exact (Finset.univ.filter fun p:RegisteredFace n=>
    x∈actualOldIncomingFaceVertices432 p).biUnion actualOldIncomingFaceLinks432

theorem actualOldIncomingFlagCompleteReadEq432(U V:Config n)(tIn:ℝ)(x:Site n)
    (h:∀e∈actualOldIncomingFlagCompleteReads432 x,U e=V e):
    actualOldIncomingFlagBad432 U tIn x=actualOldIncomingFlagBad432 V tIn x:=by
  classical
  have he:∀p:RegisteredFace n,x∈actualOldIncomingFaceVertices432 p→
      plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)=
      plaquetteGroup V p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1):=by
    intro p hp
    have hread:∀e∈actualOldIncomingFaceLinks432 p,U e=V e:=fun e he=>
      h e (Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,he⟩)
    unfold plaquetteGroup
    rw [hread _ (by simp [actualOldIncomingFaceLinks432]),
      hread _ (by simp [actualOldIncomingFaceLinks432]),
      hread _ (by simp [actualOldIncomingFaceLinks432]),
      hread _ (by simp [actualOldIncomingFaceLinks432])]
  unfold actualOldIncomingFlagBad432
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨p,hp,hU⟩
    exact ⟨p,hp,by simpa [←he p hp] using hU⟩
  · rintro ⟨p,hp,hV⟩
    exact ⟨p,hp,by simpa [he p hp] using hV⟩

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.actualOldIncomingFlagCompleteReadEq432
