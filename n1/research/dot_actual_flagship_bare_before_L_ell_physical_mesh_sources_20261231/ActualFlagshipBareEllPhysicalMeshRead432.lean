import ActualOrdinaryPhysicalMeshPlaneWave432
import ActualFlagshipBareEllCoverFourier432

/-! Actual complexification of the literal ell0 cover convolution
on the actual finite physical gauge-row carrier. Complete lifted
integer sum, not a finite keep or nearest image. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ+}

def actualFlagshipBareComplexEll0432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (F:Paper.Lattice N×HistTwo×Fin 3→ℂ):Paper.Lattice N×HistTwo×Fin 3→ℂ:=
  fun e=>∑' z:LiftVector,∑q:HistTwo,(actualFlagshipBareEllCoeff432 steps row z e.2.1 q:ℂ)*
    F (actualOrdinaryPeriodicLift e.1 z,q,e.2.2)

theorem actualFlagshipBareEllPhysicalMeshRead432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (m:LiftVector)(c:ℤ)(hM:actualPhysicalMeshMomentum432 N m∈physicalMomentumBox)
    (v:HistTwo×Fin 3→ℂ)(e:Paper.Lattice N×HistTwo×Fin 3):
    actualFlagshipBareComplexEll0432 steps row
      (fun i=>actualPhysicalCenteredMeshWave432 N m c i.1*v i.2) e=
      actualPhysicalCenteredMeshWave432 N m c e.1*
        ∑q:HistTwo,actualBareEllPhysicalScalar432 steps row e.2.1 q
          (actualPhysicalMeshMomentum432 N m)*v (q,e.2.2):=by
  let p:ActualPhysicalClosedMomentum432:=⟨actualPhysicalMeshMomentum432 N m,hM⟩
  let wave:=actualPhysicalCenteredMeshWave432 N m c e.1
  let a:=e.2.1
  let color:=e.2.2
  let f:=fun (z:LiftVector)(q:HistTwo)=>
    (actualFlagshipBareEllCoeff432 steps row z a q:ℂ)*
      Complex.exp (Complex.I*(dotLift p.val z:ℂ))
  have hS (q:HistTwo):HasSum (fun z=>f z q)
      (actualBareEllPhysicalScalar432 steps row a q p.val):=
    actualFlagshipBareEllPhysicalFourierHasSum432 J steps hA hJ κmin hmin hκ row hRow a q p
  have hR (z:LiftVector):
      (∑q:HistTwo,(actualFlagshipBareEllCoeff432 steps row z a q:ℂ)*
        (actualPhysicalCenteredMeshWave432 N m c (actualOrdinaryPeriodicLift e.1 z)*v (q,color)))=
      ∑q:HistTwo,wave*(f z q*v (q,color)):=by
    apply Finset.sum_congr rfl
    intro q _
    rw [actualPhysicalCenteredMeshWaveShift432]
    unfold f wave p
    ring
  unfold actualFlagshipBareComplexEll0432
  change (∑' z:LiftVector,∑q:HistTwo,(actualFlagshipBareEllCoeff432 steps row z a q:ℂ)*
    (actualPhysicalCenteredMeshWave432 N m c (actualOrdinaryPeriodicLift e.1 z)*v (q,color)))=_
  simp_rw [hR]
  rw [tsum_sum]
  · simp_rw [tsum_mul_left,tsum_mul_right,(hS _).tsum_eq]
    rw [←Finset.mul_sum]
    rfl
  · intro q _
    exact ((hS q).summable.mul_right (v (q,color))).mul_left wave

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareEllPhysicalMeshRead432
