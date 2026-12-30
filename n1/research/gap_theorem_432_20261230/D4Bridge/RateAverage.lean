import D4Bridge.DualPower
import D4Bridge.RateIdentify
import XuGap.ActualConjugateSpaceTest
import XuGap.ActualOriginalLocalPairFromPhysicalPoint

/-! The two conjugate compressions share a growth constant. The
small vacuum vector is only required for the backward action. -/

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped SchwartzMap InnerProductSpace FourierTransform

namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ) (d : ℝ)

def RateVacuum : Prop :=
  Tendsto (fun E : ℝ => ‖physicalPoint (X.fields.form (X.fields.conjugate a)) E 0
      X.fields.vacuum‖ / E^d) (𝓝[>] 0) (𝓝 0)

theorem rate_average (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1) (hz : Tendsto e atTop (𝓝 0))
    (w : WardLocality X.fields) {B : ℝ} {p n : ℕ} (hp : d ≤ p)
    (hB : FieldGrowth (originOp (X.fields.form a)) d B n) (hv : RateVacuum X a d)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) {f : SpaceTest} (hf : LocalTest η f)
    (R : OriginalLocalPair S e (fun i => (he i).le))
    (hR : R.F = (fun i => (X.fields.smear a (rateTest (he i) d f)).act)) :
    R.sourceAverage U S e (fun i => (he i).le)
      (fun x => (actualPositiveWeight x).re) η := by
  obtain ⟨hc,hs⟩ := actualDiamond_support η hη' f hf
  let g := actualConjugateSpaceTest f
  have hgs : tsupport ⇑g ⊆ closedBall 0 4 := by
    rw [actualConjugateSpaceTest_tsupport f]
    exact hs
  have hgc : HasCompactSupport (⇑g : Momentum → ℂ) := by
    change IsCompact (tsupport (⇑g : Momentum → ℂ))
    rw [actualConjugateSpaceTest_tsupport f]
    exact hc
  have hL (E : ℝ) (he' : 0 < E) (hu' : E ≤ 1/8) :
      ‖physicalPoint (X.fields.form a) E 0‖ ≤ B * E^d :=
    hB.low E he' (by linarith)
  have hG (E : ℝ) (he' : 0 < E) (hu' : E ≤ 1/8) :
      ‖physicalPoint (X.fields.form (X.fields.conjugate a)) E 0‖ ≤ B * E^d := by
    rw [physical_conjugate,ContinuousLinearMap.adjoint.norm_map]
    exact hL E he' hu'
  obtain ⟨P,hP,_,hA⟩ := actualOriginalLocalPair_fromPhysicalPoint X U hU e he hu hz
    a f g hc hgc (actualConjugateSpaceTest_apply f) hs hgs w (a:=d) hB.nonneg
    p hp hB.constant hB.constant hL hG hv η hη
  have eq := pair_back_unique e R P
    (hR.trans ((rate_forward X a e d he hf).trans hP.symm))
  unfold OriginalLocalPair.sourceAverage
  rw [eq]
  exact hA

end XuGap.NativeSchwartz
