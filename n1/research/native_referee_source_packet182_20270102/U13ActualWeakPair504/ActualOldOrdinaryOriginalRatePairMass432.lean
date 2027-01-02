import ActualOldOrdinaryOriginalRatePair432
import ActualOldOrdinaryOriginalGroupedProductMass432
import ActualOldOrdinaryOriginalGroupedAdjointComplete432
import ActualOldOrdinaryOriginalKTMass432
import ActualOldOrdinaryOriginalGroupedLinear432
/-! Numerical receivers for the exact paired original path structure.
The same actual physical field supplies the group transports and
weak plaquettes. Rate doubling/quadrupling is genuine same source
at spare weights, not independent fitted mass. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1500000
variable {N:ℕ}[NeZero N]{I J K Read:Type}
variable {x:I→Fin 4→ZMod N}{y:J→Fin 4→ZMod N}{z:K→Fin 4→ZMod N}
namespace ActualOldOrdinaryOriginalRatePair432

def grouped(A:ActualOldOrdinaryOriginalRatePair432 x y Read)(U:Config N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):ActualCountableColorPath I J Read:=
  actualOldOrdinaryOriginalGroupedEnd432 N (A.raw a) (A.flat a) (A.shape a).equiv x
    (actualOldOrdinaryOriginalTupleField432 U) readF a

theorem groupedMulMass(A:ActualOldOrdinaryOriginalRatePair432 x y Read)(B:ActualOldOrdinaryOriginalRatePair432 y z Read)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a T:ℝ)(ha:0<a)(hT:0≤T)
    (hWeak:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T)
    (p q b f f2 h2:ℝ≥0∞)
    (hA:actualOldOrdinaryPathMassCap432 (A.grouped U readF a) p)
    (hB:actualOldOrdinaryPathMassCap432 (B.grouped U readF a) q)
    (hB1:actualOldOrdinaryPathMassCap432 (B.raw (2*a)) b)
    (hF1:actualOldOrdinaryPathMassCap432 (A.flat (2*a)) f)
    (hF2:actualOldOrdinaryPathMassCap432 (A.flat (2*(2*a))) f2)
    (hH2:actualOldOrdinaryPathMassCap432 (B.flat (2*(2*a))) h2):
    actualOldOrdinaryPathMassCap432 ((A.mul B).grouped U readF a)
      (3*(3*(3*p)*(3*b)+3*(3*f)*(3*q)+ENNReal.ofReal (4*T*(6/a)^2)*(3*f2)*(3*h2))):=by
  constructor
  · intro i c
    -- Use any genuine output index only if one exists; empty output row is exactly zero.
    by_cases hK:Nonempty K
    · let k:=Classical.choice hK
      exact (actualOldOrdinaryOriginalGroupedProductCompleteMass432 (A.raw a) (A.flat a) (A.flat (2*a)) (A.flat (2*(2*a)))
        (B.raw a) (B.flat a) (B.raw (2*a)) (B.flat (2*(2*a))) (A.shape a) (B.shape a)
        x y z U readF a T ha hT (B.rawReserve a ha.le) (A.flatReserve a ha.le) (A.reserveFlat4 a ha.le) (B.reserveFlat4 a ha.le)
        (A.rawEnd a) (A.flatEnd a) (A.flatScalar a) (B.flatScalar a) (fun _ _ _ _ _ v _ c e=>hWeak v c e)
        p q b f f2 h2 hA hB hB1 hF1 hF2 hH2 i k c 0).1
    · haveI:IsEmpty K:=not_nonempty_iff.mp hK
      simp [ActualCountableColorPath.positiveRowMass]
  · intro k e
    by_cases hI:Nonempty I
    · let i:=Classical.choice hI
      exact (actualOldOrdinaryOriginalGroupedProductCompleteMass432 (A.raw a) (A.flat a) (A.flat (2*a)) (A.flat (2*(2*a)))
        (B.raw a) (B.flat a) (B.raw (2*a)) (B.flat (2*(2*a))) (A.shape a) (B.shape a)
        x y z U readF a T ha hT (B.rawReserve a ha.le) (A.flatReserve a ha.le) (A.reserveFlat4 a ha.le) (B.reserveFlat4 a ha.le)
        (A.rawEnd a) (A.flatEnd a) (A.flatScalar a) (B.flatScalar a) (fun _ _ _ _ _ v _ c e=>hWeak v c e)
        p q b f f2 h2 hA hB hB1 hF1 hF2 hH2 i k 0 e).2
    · haveI:IsEmpty I:=not_nonempty_iff.mp hI
      simp [ActualCountableColorPath.positiveColumnMass]

theorem groupedAdjMass(A:ActualOldOrdinaryOriginalRatePair432 x y Read)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a T:ℝ)(ha:0<a)(hT:0≤T)
    (hWeak:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T)
    (p f:ℝ≥0∞)(hA:actualOldOrdinaryPathMassCap432 (A.grouped U readF a) p)
    (hF:actualOldOrdinaryPathMassCap432 (A.flat (2*(2*a))) f):
    actualOldOrdinaryPathMassCap432 (A.adj.grouped U readF a) (p+3*ENNReal.ofReal (4*T*(6/a)^2)*(3*f)):=by
  constructor
  · intro j e
    by_cases hI:Nonempty I
    · let i:=Classical.choice hI
      exact (actualOldOrdinaryOriginalGroupedAdjointComplete432 (A.raw a) (A.flat a) (A.flat (2*(2*a))) (A.shape a)
        x y U readF a T ha hT (A.reserveFlat4 a ha.le) (A.rawEnd a) (A.flatEnd a) (A.flatScalar a)
        (fun _ _ _ v _ c e=>hWeak v c e) p f hA hF i j 0 e).1
    · haveI:IsEmpty I:=not_nonempty_iff.mp hI
      simp [ActualCountableColorPath.positiveRowMass]
  · intro i c
    by_cases hJ:Nonempty J
    · let j:=Classical.choice hJ
      exact (actualOldOrdinaryOriginalGroupedAdjointComplete432 (A.raw a) (A.flat a) (A.flat (2*(2*a))) (A.shape a)
        x y U readF a T ha hT (A.reserveFlat4 a ha.le) (A.rawEnd a) (A.flatEnd a) (A.flatScalar a)
        (fun _ _ _ v _ c e=>hWeak v c e) p f hA hF i j c 0).2
    · haveI:IsEmpty J:=not_nonempty_iff.mp hJ
      simp [ActualCountableColorPath.positiveColumnMass]

theorem groupedAddMass(A B:ActualOldOrdinaryOriginalRatePair432 x y Read)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)
    (p q:ℝ≥0∞)(hA:actualOldOrdinaryPathMassCap432 (A.grouped U readF a) p)
    (hB:actualOldOrdinaryPathMassCap432 (B.grouped U readF a) q):
    actualOldOrdinaryPathMassCap432 ((A.add B).grouped U readF a) (p+q):=by
  have he i j c e:((A.add B).grouped U readF a).positiveEntryMass i j c e=
      (A.grouped U readF a).positiveEntryMass i j c e+(B.grouped U readF a).positiveEntryMass i j c e:=
    actualOldOrdinaryOriginalGroupedAddMass432 N (A.raw a) (A.flat a) (B.raw a) (B.flat a)
      (A.shape a) (B.shape a) x (actualOldOrdinaryOriginalTupleField432 U) readF a i j c e
  constructor
  · intro i c
    unfold ActualCountableColorPath.positiveRowMass
    simp only [he,ENNReal.tsum_add]
    exact add_le_add (hA.1 i c) (hB.1 i c)
  · intro j e
    unfold ActualCountableColorPath.positiveColumnMass
    simp only [he,ENNReal.tsum_add]
    exact add_le_add (hA.2 j e) (hB.2 j e)

theorem groupedScaleMass(A:ActualOldOrdinaryOriginalRatePair432 x y Read)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(c:ℂ)
    (p:ℝ≥0∞)(hA:actualOldOrdinaryPathMassCap432 (A.grouped U readF a) p):
    actualOldOrdinaryPathMassCap432 ((A.scale c c).grouped U readF a) (ENNReal.ofReal ‖c‖*p):=by
  have he i j c' e:((A.scale c c).grouped U readF a).positiveEntryMass i j c' e=
      ENNReal.ofReal ‖c‖*(A.grouped U readF a).positiveEntryMass i j c' e:=
    actualOldOrdinaryOriginalGroupedScaleMass432 N (A.raw a) (A.flat a) (A.shape a) c
      x (actualOldOrdinaryOriginalTupleField432 U) readF a i j c' e
  constructor
  · intro i c'
    unfold ActualCountableColorPath.positiveRowMass
    simp only [he,ENNReal.tsum_mul_left]
    exact mul_le_mul_left' (hA.1 i c') _
  · intro j e
    unfold ActualCountableColorPath.positiveColumnMass
    simp only [he,ENNReal.tsum_mul_left]
    exact mul_le_mul_left' (hA.2 j e) _

end ActualOldOrdinaryOriginalRatePair432
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.groupedMulMass
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.groupedAdjMass
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.groupedAddMass
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalRatePair432.groupedScaleMass
