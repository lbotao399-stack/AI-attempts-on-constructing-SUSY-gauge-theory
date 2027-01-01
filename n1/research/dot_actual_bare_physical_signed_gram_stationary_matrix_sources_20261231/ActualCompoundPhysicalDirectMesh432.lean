import ActualFlagshipBarePhysicalDirectMesh432
import ActualOrdinaryEllPhysicalMeshRead432

/-! Compound hard2 history actual direct fine physical mesh rows.
Same signed physical geometry as ordinary-only bare, separate
literal inherited covariance/ell source. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N:ℕ+}

def actualCompoundComplexDirectRow432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(center:Paper.Lattice N)(h:ActualOrdinaryStationaryChannel)
    (A:actualPhysicalComplexPotential432 N)(x:Paper.Lattice N)(r:HistDoubledTwo)(c:Fin 3):ℂ:=
  let F:=actualOrdinaryComplexF1432 (actualOrdinaryComplexSignedPotential432 center h A)
  (actualOrdinaryStationaryChannelScale:ℂ)*
    match r with
    | .inl f=>(Real.sqrt row.cdfine:ℂ)*F (x,f,c)
    | .inr f=>actualOrdinaryComplexEll0432 steps row F (x,f,c)

theorem actualCompoundComplexEll0Real432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (F:ActualOrdinaryFineCurvature N)(e:Paper.Lattice N×HistTwo×Fin 3):
    actualOrdinaryComplexEll0432 steps row (fun a=>(F a:ℂ)) e=
      (actualOrdinaryStationaryEll0 steps row F e:ℂ):=by
  unfold actualOrdinaryComplexEll0432 actualOrdinaryStationaryEll0
  rw [Complex.ofReal_tsum]
  push_cast
  rfl

theorem actualCompoundComplexDirectMesh432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (m:LiftVector)(c0:ℤ)(hM:actualPhysicalMeshMomentum432 N m∈physicalMomentumBox)
    (h:ActualOrdinaryStationaryChannel)(v:Fin 4×Fin 3→ℂ)
    (x:Paper.Lattice N)(r:HistDoubledTwo)(c:Fin 3):
    let S:=actualDiagonalHistory steps
    let p:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
    actualCompoundComplexDirectRow432 steps row (fun _=>(c0:ZMod N.val)) h
      (fun e=>actualPhysicalCenteredMeshWave432 N m c0 e.1.1*v (e.1.2,e.2)) x r c=
      (actualOrdinaryStationaryChannelScale:ℂ)*
      actualPhysicalCenteredMeshWave432 N (actualPhysicalSignedMeshIndex432 h m) c0 x*
      actualPositiveCurvatureAmplitude432 S row (actualHistorySignedMomentum432 h p)
        (actualSignedMomentumAmplitude432 h p (fun i=>v (i,c))) r:=by
  dsimp only
  let S:=actualDiagonalHistory steps
  let p:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
  let n:=actualPhysicalSignedMeshIndex432 h m
  let v':=actualPhysicalSignedAmplitude432 (N:=N) m h v
  let F:=fun e:Paper.Lattice N×HistTwo×Fin 3=>
    actualPhysicalCenteredMeshWave432 N n c0 e.1*
      (∑i:Fin 4,histD1 (actualHistorySignedMomentum432 h p) e.2.1 i*v' (i,e.2.2))
  have hA':actualOrdinaryComplexSignedPotential432 (fun _=>(c0:ZMod N.val)) h
      (fun e=>actualPhysicalCenteredMeshWave432 N m c0 e.1.1*v (e.1.2,e.2))=
      fun e=>actualPhysicalCenteredMeshWave432 N n c0 e.1.1*v' (e.1.2,e.2):=by
    funext e
    exact actualOrdinaryComplexSignedMeshRead432 m c0 h v e
  have hF:actualOrdinaryComplexF1432 (fun e=>actualPhysicalCenteredMeshWave432 N n c0 e.1.1*
      v' (e.1.2,e.2))=F:=by
    funext e
    rw [actualOrdinaryComplexF1MeshHistD1432,actualSignedPhysicalMeshMomentum432]
    rfl
  have hV':∀i,v' (i,c)=actualSignedMomentumAmplitude432 h p (fun i=>v (i,c)) i:=
    fun i=>actualSignedPhysicalAmplitudeRebind432 m h v i c
  unfold actualCompoundComplexDirectRow432
  rw [hA',hF]
  unfold actualPositiveCurvatureAmplitude432
  rw [←Matrix.mulVec_mulVec]
  cases r with
  | inl f=>
    simp only [F,actualJSymbol,Matrix.mulVec,dotProduct]
    simp [hV',mul_assoc]
  | inr f=>
    have he:=actualOrdinaryEllPhysicalMeshRead432 J steps hA hJ κmin hmin hκ row hRow
      n c0 (actualSignedPhysicalMeshInBox432 m h hM)
      (fun e=>∑i:Fin 4,histD1 (actualHistorySignedMomentum432 h p) e.1 i*v' (i,e.2)) (x,f,c)
    change _*actualOrdinaryComplexEll0432 steps row F (x,f,c)=_
    rw [show actualOrdinaryComplexEll0432 steps row F (x,f,c)=_ from he]
    unfold actualEllPhysicalBoxValue432
    rw [actualSignedPhysicalMeshMomentum432]
    simp only [actualJSymbol,Matrix.mulVec,dotProduct,hV']
    ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCompoundComplexDirectMesh432
