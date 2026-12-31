import ActualOldRegisteredPhysicalRowsMeasurable432

/-! Original actual incoming fine Bad(U) §11.1/7.4:
all four true incident vertices of EACH physical positive
plaquette whose chord exceeds the actual input threshold.
This is a current queried raw guard for q or old K,
not the final output-only flag halo. No derivative. -/
namespace Step17Source.Occupied.HardTwo
open XuGap ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualRepairReferenceMeasurable851
open MeasureTheory Set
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

theorem actualOldIncomingFlagBadMeasurable432(tIn:ℝ)(x:Site n):
    MeasurableSet {U:Config n|actualOldIncomingFlagBad432 U tIn x=true}:=by
  classical
  let P:={p:RegisteredFace n//x∈actualOldIncomingFaceVertices432 p}
  have he:{U:Config n|actualOldIncomingFlagBad432 U tIn x=true}=
    ⋃p:P,{U:Config n|tIn<chord (plaquetteGroup U p.val.1
      (orderedFaceAxis p.val.2 0) (orderedFaceAxis p.val.2 1))}:=by
    ext U
    simp [actualOldIncomingFlagBad432,P,exists_prop]
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  exact measurableSet_lt measurable_const
    (chordContinuous.comp (actualOldPlaquetteGroupContinuous432 p.val.1 _ _)).measurable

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
  apply congrArg decide
  apply propext
  constructor
  · rintro ⟨p,hp,hU⟩
    exact ⟨p,hp,by simpa [←he p hp] using hU⟩
  · rintro ⟨p,hp,hV⟩
    exact ⟨p,hp,by simpa [he p hp] using hV⟩

end
end Step17Source.Occupied.HardTwo
