import ChargeLimit.RemoteBound
import ChargeLimit.EuclideanEstimates

/-! Long-range order of the conjugate bilinears. The mean is
over the original sector law, possibly non-atomic. Its second
moment is obtained without any four-point hypothesis. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered
open Physical GNS Tubes

variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data}
    {L : Regulators} {g : Test}

theorem SignedLimits.remote (h : SignedLimits L P D) (hw : ∀ᵐ s ∂P, WightmanData (D s))
    (hg : Before g) :
    Integrable (fun s => ‖(D s).moment (singleWord g)‖^2) P ∧
    Tendsto (fun n => (remotePair L.table g n).re) atTop
      (𝓝 (∫ s, ‖(D s).moment (singleWord g)‖^2 ∂P)) := by
  let a (n : ℕ) (s : S) := (remotePair (D s) g n).re
  let b (s : S) := ‖(D s).moment (singleWord g)‖^2
  let c (s : S) := remoteCost * ‖(D s).euclideanPair (reflect g) g‖
  have hr (n : ℕ) : MeanValue P (fun s => remotePair (D s) g n) (remotePair L.table g n) :=
    h.mean_read pairLabels _ (hg.retreat n).ordered.ordered2
  have hm (n : ℕ) : AEStronglyMeasurable (a n) P := (hr n).integrable.re.aestronglyMeasurable
  have he (n : ℕ) : (∫ s, a n s ∂P) = (remotePair L.table g n).re :=
    (integral_re (hr n).integrable).trans (congrArg Complex.re (hr n).mean)
  have hc : Integrable c P :=
    (h.mean_read pairLabels _ hg.ordered.ordered2).integrable.norm.const_mul _
  have hb (n : ℕ) : ∀ᵐ s ∂P, ‖a n s‖ ≤ c s :=
    hw.mono fun _ p => p.remote_bound hg n
  have ht : ∀ᵐ s ∂P, Tendsto (fun n => a n s) atTop (𝓝 (b s)) :=
    hw.mono fun _ p => p.single_limit hg
  refine ⟨hc.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_,
    (tendsto_integral_of_dominated_convergence c hm hc hb ht).congr he⟩
  filter_upwards [ht,ae_all_iff.mpr hb] with s hs hu
  exact le_of_tendsto hs.norm (Eventually.of_forall hu)

end ChargeLimit.Ordered
