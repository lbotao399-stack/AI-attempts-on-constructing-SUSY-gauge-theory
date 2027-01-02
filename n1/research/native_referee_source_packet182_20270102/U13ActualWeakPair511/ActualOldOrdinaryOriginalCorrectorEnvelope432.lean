import ActualOldOrdinaryOriginalCompressionEnvelope432
import ActualOldOrdinaryOriginalCorrectorGroupedZero432
import ActualOldOrdinaryOriginalCorrectorZeroPositiveMass432
/-! Exact actual corrector envelope at zero spectral parameter
using true previous before-L Fourier cap at all three rates.
The grouped part is identically zero, not a numerical approximation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
open ActualOldOrdinaryOriginalRatePair432

theorem actualOldOrdinaryOriginalCorrectorEnvelope432(J:ℕ):
    ∃η B:ℝ,0<η ∧ 0<B ∧
    ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(N M:ℕ)[NeZero N][NeZero M],N=s.L*M→
      ∀(Read:Type)(U:Config N)(cut:Fin 4→ZMod N)
        (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ),0≤a→4*a≤η/(2*(s.L:ℝ)^3)→
      let A:=actualOldOrdinaryOriginalCorrectorRatePair432 (N:=N) (M:=M) s tail 0 (actualOldOrdinaryOriginalTupleField432 U) cut readF
      Envelope A U readF a (ENNReal.ofReal (B*(s.L:ℝ)^14)) 0:=by
  obtain ⟨η,M0,B,hη,hM0,hB,hA⟩:=actualOldOrdinaryOriginalCorrectorZeroPositiveMass432 J
  refine ⟨η,B,hη,hB,?_⟩
  intro s tail hJ hAd hm ho N M hN hM hNM Read U cut readF a ha haη
  letI:=hN
  letI:=hM
  let A:=actualOldOrdinaryOriginalCorrectorRatePair432 (N:=N) (M:=M) s tail 0 (actualOldOrdinaryOriginalTupleField432 U) cut readF
  let C:=ENNReal.ofReal (B*(s.L:ℝ)^14)
  have hM(V:((Fin 4→ZMod N)×Fin 4)→SU2)(r:ℝ)(hr:0≤r)(h:r≤4*a):
      actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail 0 V cut readF r) C:=by
    constructor
    · intro x c;exact (hA s tail hJ hAd hm ho N M hNM Read V cut readF r hr (h.trans haη) x c).1
    · intro x c;exact (hA s tail hJ hAd hm ho N M hNM Read V cut readF r hr (h.trans haη) x c).2
  refine ⟨hM _ a ha (by linarith),hM _ (2*a) (by positivity) (by linarith),hM _ (2*(2*a)) (by positivity) (by linarith),
    hM _ a ha (by linarith),hM _ (2*a) (by positivity) (by linarith),hM _ (2*(2*a)) (by positivity) (by linarith),?_,?_⟩
  · intro x c;exact (actualOldOrdinaryOriginalCorrectorGroupedMassZero432 N M s tail 0 (actualOldOrdinaryOriginalTupleField432 U) cut readF a x x c c).1.le
  · intro x c;exact (actualOldOrdinaryOriginalCorrectorGroupedMassZero432 N M s tail 0 (actualOldOrdinaryOriginalTupleField432 U) cut readF a x x c c).2.le
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCorrectorEnvelope432
