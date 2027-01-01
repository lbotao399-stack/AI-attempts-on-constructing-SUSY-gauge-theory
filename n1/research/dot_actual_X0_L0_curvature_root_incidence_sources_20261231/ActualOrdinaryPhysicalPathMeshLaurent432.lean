import ActualOrdinaryPhysicalStationaryRectangle432
import ActualOrdinaryPhysicalQboxMesh432

/-! Literal actual signed physical path Laurent polynomial on
fine periodic gauge waves. A negative path edge reads its true
stored predecessor, and then transports the remaining prefix.
This is the actual X0 pair-response row source. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ+}

def actualComplexPhysicalStepRead432 (A:actualPhysicalComplexPotential432 N)
    (c:Fin 3)(x:Paper.Lattice N)(s:Step):ℂ:=
  match s with
  | .inl i=>A ((x,i),c)
  | .inr i=> -A ((x-Paper.unitStep i,i),c)

def actualComplexPhysicalPathRead432 (A:actualPhysicalComplexPotential432 N)
    (c:Fin 3)(x:Paper.Lattice N):List Step→ℂ
  | []=>0
  | s::p=>actualComplexPhysicalStepRead432 A c x s+
    actualComplexPhysicalPathRead432 A c (actualOccupiedPaperEnd x s) p

theorem actualComplexPhysicalPathRealRead432 (A:FirstStationaryPotential N)
    (c:Fin 3)(x:Paper.Lattice N)(p:List Step):
    actualComplexPhysicalPathRead432 (fun e=>(A e:ℂ)) c x p=
      (actualStationaryLinearPathIntegral A c x p:ℂ):=by
  rw [actualStationaryLinearPathRead_rebind432]
  induction p generalizing x with
  | nil=>simp [actualComplexPhysicalPathRead432,actualPhysicalLinearPathRead432]
  | cons s p ih=>
    cases s <;>
      simp [actualComplexPhysicalPathRead432,actualComplexPhysicalStepRead432,actualPhysicalLinearPathRead432,
        actualPhysicalLinearStepRead432,actualOccupiedPaperPositiveRead,ih]

def actualPhysicalStepPhase432 (p:HistMomentum)(s:Step):ℂ:=
  match s with
  | .inl i=>Complex.exp (Complex.I*p i)
  | .inr i=>Complex.exp (-Complex.I*p i)

def actualPhysicalStepAmplitude432 (p:HistMomentum)(v:Fin 4→ℂ)(s:Step):ℂ:=
  match s with
  | .inl i=>v i
  | .inr i=> -Complex.exp (-Complex.I*p i)*v i

def actualPhysicalRouteWaveCoeff432 (p:HistMomentum)(v:Fin 4→ℂ):List Step→ℂ
  | []=>0
  | s::q=>actualPhysicalStepAmplitude432 p v s+
      actualPhysicalStepPhase432 p s*actualPhysicalRouteWaveCoeff432 p v q

theorem actualPhysicalPathMeshRead432 (m:LiftVector)(c0:ℤ)(v:Fin 4×Fin 3→ℂ)
    (c:Fin 3)(x:Paper.Lattice N)(q:List Step):
    actualComplexPhysicalPathRead432 (fun e=>actualPhysicalCenteredMeshWave432 N m c0 e.1.1*
      v (e.1.2,e.2)) c x q=
    actualPhysicalCenteredMeshWave432 N m c0 x*
      actualPhysicalRouteWaveCoeff432 (fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ))
        (fun i=>v (i,c)) q:=by
  induction q generalizing x with
  | nil=>simp [actualComplexPhysicalPathRead432,actualPhysicalRouteWaveCoeff432]
  | cons s q ih=>
    rw [actualComplexPhysicalPathRead432,actualPhysicalRouteWaveCoeff432,ih]
    cases s with
    | inl i=>
      simp only [actualComplexPhysicalStepRead432,actualPhysicalStepAmplitude432,actualPhysicalStepPhase432,
        actualOccupiedPaperEnd]
      rw [actualPhysicalMeshPositiveStep432]
      ring
    | inr i=>
      simp only [actualComplexPhysicalStepRead432,actualPhysicalStepAmplitude432,actualPhysicalStepPhase432,
        actualOccupiedPaperEnd]
      rw [actualPhysicalMeshNegativeStep432]
      ring

theorem actualPhysicalRouteWaveCoeffAppend432 (p:HistMomentum)(v:Fin 4→ℂ)(a b:List Step):
    actualPhysicalRouteWaveCoeff432 p v (a++b)=actualPhysicalRouteWaveCoeff432 p v a+
      (a.map (actualPhysicalStepPhase432 p)).prod*actualPhysicalRouteWaveCoeff432 p v b:=by
  induction a with
  | nil=>simp [actualPhysicalRouteWaveCoeff432]
  | cons s a ih=>
    simp [actualPhysicalRouteWaveCoeff432,ih,mul_add]
    ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalPathMeshRead432
