import D4Bridge.CanonicalRead
import D4Bridge.DualPower
import XuGap.ActualOriginalLocalPairFromPhysicalPoint
import XuGap.ActualConjugateSpaceTest

/-! Transfer the physical square average to the canonical pair using
only the equality of its adjoint action on the original smooth core. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)

def VacuumSmall : Prop :=
  Tendsto (fun E : ℝ => ‖originOp (X.fields.form (X.fields.conjugate a)) E
    X.fields.vacuum‖ / E^5) (𝓝[>] 0) (𝓝 0)

theorem canonical_average (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1) (hz : Tendsto e atTop (𝓝 0))
    (w : WardLocality X.fields) (ha : FifthBound (X.fields.form a)) (hv : VacuumSmall X a)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) {f : SpaceTest} (hf : LocalTest η f) :
    (physicalPair X a e he hu ha hf).sourceAverage U S e (fun i => (he i).le)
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
  obtain ⟨C,hC,hB⟩ := dual_power X a ha
  have hV : Tendsto (fun E : ℝ => ‖physicalPoint (X.fields.form (X.fields.conjugate a)) E 0
      X.fields.vacuum‖ / E^(5:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    rw [show (5:ℝ) = ↑(5:ℕ) by norm_num]
    simp only [Real.rpow_natCast]
    exact hv
  obtain ⟨P,hP,_,hA⟩ := actualOriginalLocalPair_fromPhysicalPoint X U hU e he hu hz
    a f g hc hgc (actualConjugateSpaceTest_apply f) hs hgs w (a:=5) (by norm_num)
    5 (by norm_num) hC hC (fun E h h' => (hB E h h').1)
    (fun E h h' => (hB E h h').2) hV η hη
  have eq := pair_back_unique e (physicalPair X a e he hu ha hf) P
    ((canonical_forward X a e he hu ha hf).trans hP.symm)
  unfold OriginalLocalPair.sourceAverage
  rw [eq]
  exact hA

#print axioms XuGap.NativeSchwartz.VacuumSmall
#print axioms XuGap.NativeSchwartz.canonical_average
end XuGap.NativeSchwartz
