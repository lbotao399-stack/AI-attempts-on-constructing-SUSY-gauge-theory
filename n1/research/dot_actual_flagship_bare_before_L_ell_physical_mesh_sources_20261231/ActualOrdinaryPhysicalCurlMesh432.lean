import ActualOrdinaryPhysicalMeshPlaneWave432
import ActualFirstUncutPhysicalCurlRebind432
import ActualHistoryExteriorD2D1432

/-! Literal four-edge stationary physical F1, its complexification,
and exact actual forward gauge-wave curl. Negative stored edges
use predecessor reads; no AP phase on physical gauge rows. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ+}

def actualPhysicalComplexPotential432 (N:ℕ+):Type:=
  (Paper.Lattice N×Fin 4)×Fin 3→ℂ

def actualOrdinaryComplexF1432 (A:actualPhysicalComplexPotential432 N):
    Paper.Lattice N×HistTwo×Fin 3→ℂ:=
  fun e=>
    let i:=orderedFaceAxis e.2.1 0
    let j:=orderedFaceAxis e.2.1 1
    A ((e.1,i),e.2.2)+A ((e.1+Paper.unitStep i,j),e.2.2)-
      A ((e.1+Paper.unitStep j,i),e.2.2)-A ((e.1,j),e.2.2)

theorem actualOrdinaryComplexF1RealRead432 (A:FirstStationaryPotential N)
    (e:Paper.Lattice N×HistTwo×Fin 3):
    actualOrdinaryComplexF1432 (fun x=>(A x:ℂ)) e=(actualOrdinaryStationaryF1 A e:ℂ):=by
  let i:=orderedFaceAxis e.2.1 0
  let j:=orderedFaceAxis e.2.1 1
  have he:e.1+Paper.unitStep i+Paper.unitStep j-Paper.unitStep i=e.1+Paper.unitStep j:=by abel
  have he':e.1+Paper.unitStep j-Paper.unitStep j=e.1:=by abel
  unfold actualOrdinaryStationaryF1 actualOrdinaryComplexF1432
  rw [actualStationaryLinearPathRead_rebind432]
  simp only [actualOrdinaryStationaryPlaquette,actualPhysicalLinearPathRead432,actualPhysicalLinearStepRead432,
    actualOccupiedPaperPositiveRead,actualOccupiedPaperEnd,he,he',add_zero]
  push_cast
  ring

theorem actualPhysicalMeshPositiveStep432 (m:LiftVector)(c:ℤ)(x:Paper.Lattice N)(i:Fin 4):
    actualPhysicalCenteredMeshWave432 N m c (x+Paper.unitStep i)=
      actualPhysicalCenteredMeshWave432 N m c x*
        Complex.exp (Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)):=by
  have he:x+Paper.unitStep i=actualOrdinaryPeriodicLift x (Pi.single i 1):=by
    funext j
    by_cases h:j=i <;> simp [actualOrdinaryPeriodicLift,Paper.unitStep,Pi.single_apply,h,Pi.add_apply]
  rw [he,actualPhysicalCenteredMeshWaveShift432]
  unfold dotLift
  simp [Pi.single_apply]

theorem actualOrdinaryComplexF1MeshRead432 (m:LiftVector)(c:ℤ)
    (v:Fin 4×Fin 3→ℂ)(e:Paper.Lattice N×HistTwo×Fin 3):
    let p:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
    let i:=orderedFaceAxis e.2.1 0
    let j:=orderedFaceAxis e.2.1 1
    actualOrdinaryComplexF1432 (fun a=>actualPhysicalCenteredMeshWave432 N m c a.1.1*
      v (a.1.2,a.2)) e=
      actualPhysicalCenteredMeshWave432 N m c e.1*
        (histQ p i*v (j,e.2.2)-histQ p j*v (i,e.2.2)):=by
  dsimp [actualOrdinaryComplexF1432]
  rw [actualPhysicalMeshPositiveStep432,actualPhysicalMeshPositiveStep432]
  unfold histQ
  ring

theorem actualHistD1FaceRead432 (p:HistMomentum)(f:HistTwo)(v:Fin 4→ℂ):
    (∑j:Fin 4,histD1 p f j*v j)=
      histQ p (orderedFaceAxis f 0)*v (orderedFaceAxis f 1)-
        histQ p (orderedFaceAxis f 1)*v (orderedFaceAxis f 0):=by
  have h:f=actualHistFace01_432∨f=actualHistFace02_432∨f=actualHistFace03_432∨
      f=actualHistFace12_432∨f=actualHistFace13_432∨f=actualHistFace23_432:=by
    revert f
    decide
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [histD1,actualHistFace01_432,actualHistFace02_432,actualHistFace03_432,
      actualHistFace12_432,actualHistFace13_432,actualHistFace23_432,orderedFaceAxis,
      Fin.sum_univ_succ,Finset.sum_insert,Finset.sum_singleton,Finset.filter_insert] <;> ring

theorem actualOrdinaryComplexF1MeshHistD1432 (m:LiftVector)(c:ℤ)
    (v:Fin 4×Fin 3→ℂ)(e:Paper.Lattice N×HistTwo×Fin 3):
    actualOrdinaryComplexF1432 (fun a=>actualPhysicalCenteredMeshWave432 N m c a.1.1*
      v (a.1.2,a.2)) e=
      actualPhysicalCenteredMeshWave432 N m c e.1*
      ∑j:Fin 4,histD1 (fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)) e.2.1 j*v (j,e.2.2):=by
  rw [actualOrdinaryComplexF1MeshRead432,actualHistD1FaceRead432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryComplexF1MeshHistD1432
