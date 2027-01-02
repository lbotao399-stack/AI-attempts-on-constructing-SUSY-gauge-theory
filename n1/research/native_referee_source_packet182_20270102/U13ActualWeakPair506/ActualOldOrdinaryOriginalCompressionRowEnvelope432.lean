import ActualOldOrdinaryOriginalRatePairCompression432
import ActualOldOrdinaryOriginalRateEnvelope432
import ActualOldOrdinaryOriginalGroupedAFAGMass432
/-! Actual AF/AG paired row envelope at a,2a,4a. The same
literal chiral row, original S/S† and complex wave. Grouped
mass uses the actual adjoint reverse Stokes and active wave
source, not the ungrouped row bound. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}
open ActualOldOrdinaryOriginalRatePair432

theorem actualOldOrdinaryOriginalAFAGRawCap432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (z:ℂ)(hz:‖z‖≤1)(m:ℝ≥0∞)(hS:actualOldOrdinaryPathMassCap432 S m):
    actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalColorAF432 S z) (1+ENNReal.ofReal (Real.exp (1/2))*m) ∧
    actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalColorAG432 S z) (1+ENNReal.ofReal (Real.exp (1/2))*m):=by
  have hE:=ENNReal.ofReal_le_ofReal (actualOldOrdinaryOriginalWaveScalarSmall432 z hz).2.1
  let i:ActualOldOrdinaryOriginalCompression432 N M:=.inl ⟨(0,0),by change (0:ℕ)<2;omega⟩
  have hC:1+ENNReal.ofReal ‖Complex.exp (z/2)‖*m≤1+ENNReal.ofReal (Real.exp (1/2))*m:=
    add_le_add le_rfl (mul_le_mul_right' hE m)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro k c;exact ((actualOldOrdinaryOriginalColorAFMass432 S z m hS.1 hS.2 k (0,0) c 0).1).trans hC
  · intro j e;exact ((actualOldOrdinaryOriginalColorAFMass432 S z m hS.1 hS.2 i j 0 e).2).trans hC
  · intro k c;exact ((actualOldOrdinaryOriginalColorAGMass432 S z m hS.1 hS.2 k (0,0) c 0).1).trans hC
  · intro j e;exact ((actualOldOrdinaryOriginalColorAGMass432 S z m hS.1 hS.2 i j 0 e).2).trans hC

theorem actualOldOrdinaryOriginalRowEnvelope432(L:ℕ)
    (S:ActualOldOrdinaryOriginalSRatePair432 N M L Read)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a T:ℝ)(ha:0<a)(hT:0≤T)
    (hWeak:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T)
    (z:ℂ)(hz:‖z‖≤1)(m p:ℝ≥0∞)(hS:Envelope S U readF a m p):
    let C:=ENNReal.ofReal (Real.exp (1/2))
    let eA:=C*(p+3*ENNReal.ofReal (4*T*(6/a)^2)*(3*m))+3*ENNReal.ofReal ‖z‖*(3*m)
    let eG:=C*p+3*ENNReal.ofReal ‖z‖*(3*m)
    Envelope (actualOldOrdinaryOriginalAFRatePair432 L S z) U readF a (1+C*m) eA ∧
      Envelope (actualOldOrdinaryOriginalAGRatePair432 L S z) U readF a (1+C*m) eG:=by
  let hAdj:=Envelope.adj ha hT hWeak hS
  have hz0:‖(0:ℂ)‖≤1:=by simp
  let C:=ENNReal.ofReal (Real.exp (1/2))
  let eA:=C*(p+3*ENNReal.ofReal (4*T*(6/a)^2)*(3*m))+3*ENNReal.ofReal ‖z‖*(3*m)
  let eG:=C*p+3*ENNReal.ofReal ‖z‖*(3*m)
  let siteC:=fun x:ActualOldOrdinaryOriginalNativeSpin432 M=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1
  have hAW i j c e:=actualOldOrdinaryOriginalGroupedWaveComplete432 N (S.adj.raw a) (S.adj.flat a) (S.adj.flat (2*a))
    (S.adj.shape a) siteC (actualOldOrdinaryOriginalTupleField432 U) readF a z hz (S.adj.flatReserve a ha.le)
    (S.adj.flatScalar a) (p+3*ENNReal.ofReal (4*T*(6/a)^2)*(3*m)) m hAdj.grp hAdj.flat2 i j c e
  have hGW i j c e:=actualOldOrdinaryOriginalGroupedWaveComplete432 N (S.raw a) (S.flat a) (S.flat (2*a))
    (S.shape a) Prod.fst (actualOldOrdinaryOriginalTupleField432 U) readF a z hz (S.flatReserve a ha.le)
    (S.flatScalar a) p m hS.grp hS.flat2 i j c e
  let AF:=actualOldOrdinaryOriginalAFRatePair432 L S z
  let AG:=actualOldOrdinaryOriginalAGRatePair432 L S z
  have hAF:actualOldOrdinaryPathMassCap432 (AF.grouped U readF a) eA:=by
    constructor
    · intro i c;exact (actualOldOrdinaryOriginalGroupedAFMass432 L (S.raw a) (S.flat a) (S.shape a)
        (actualOldOrdinaryOriginalTupleField432 U) readF a z eA
        ⟨fun i c=>(hAW i (0,0) c 0).1,fun j e=>(hAW (0,0) j 0 e).2⟩ i (0,0) c 0).1
    · intro j e
      let i:ActualOldOrdinaryOriginalCompression432 N M:=.inl ⟨(0,0),by change (0:ℕ)<2;omega⟩
      exact (actualOldOrdinaryOriginalGroupedAFMass432 L (S.raw a) (S.flat a) (S.shape a)
        (actualOldOrdinaryOriginalTupleField432 U) readF a z eA
        ⟨fun i c=>(hAW i (0,0) c 0).1,fun j e=>(hAW (0,0) j 0 e).2⟩ i j 0 e).2
  have hAG:actualOldOrdinaryPathMassCap432 (AG.grouped U readF a) eG:=by
    constructor
    · intro i c;exact (actualOldOrdinaryOriginalGroupedAGMass432 L (S.raw a) (S.flat a) (S.shape a)
        (actualOldOrdinaryOriginalTupleField432 U) readF a z eG
        ⟨fun i c=>(hGW i (0,0) c 0).1,fun j e=>(hGW (0,0) j 0 e).2⟩ i (0,0) c 0).1
    · intro j e
      let i:ActualOldOrdinaryOriginalCompression432 N M:=.inl ⟨(0,0),by change (0:ℕ)<2;omega⟩
      exact (actualOldOrdinaryOriginalGroupedAGMass432 L (S.raw a) (S.flat a) (S.shape a)
        (actualOldOrdinaryOriginalTupleField432 U) readF a z eG
        ⟨fun i c=>(hGW i (0,0) c 0).1,fun j e=>(hGW (0,0) j 0 e).2⟩ i j 0 e).2
  refine ⟨⟨?_,?_,?_,?_,?_,?_,hAF⟩,⟨?_,?_,?_,?_,?_,?_,hAG⟩⟩
  · exact (actualOldOrdinaryOriginalAFAGRawCap432 _ z hz m hS.raw0).1
  · exact (actualOldOrdinaryOriginalAFAGRawCap432 _ z hz m hS.raw2).1
  · exact (actualOldOrdinaryOriginalAFAGRawCap432 _ z hz m hS.raw4).1
  · exact (actualOldOrdinaryOriginalAFAGRawCap432 _ 0 hz0 m hS.flat0).1
  · exact (actualOldOrdinaryOriginalAFAGRawCap432 _ 0 hz0 m hS.flat2).1
  · exact (actualOldOrdinaryOriginalAFAGRawCap432 _ 0 hz0 m hS.flat4).1
  · exact (actualOldOrdinaryOriginalAFAGRawCap432 _ z hz m hS.raw0).2
  · exact (actualOldOrdinaryOriginalAFAGRawCap432 _ z hz m hS.raw2).2
  · exact (actualOldOrdinaryOriginalAFAGRawCap432 _ z hz m hS.raw4).2
  · exact (actualOldOrdinaryOriginalAFAGRawCap432 _ 0 hz0 m hS.flat0).2
  · exact (actualOldOrdinaryOriginalAFAGRawCap432 _ 0 hz0 m hS.flat2).2
  · exact (actualOldOrdinaryOriginalAFAGRawCap432 _ 0 hz0 m hS.flat4).2
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAFAGRawCap432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalRowEnvelope432
