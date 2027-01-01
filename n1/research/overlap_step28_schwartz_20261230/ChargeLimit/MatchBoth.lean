import ChargeLimit.MatchContinuous
import ChargeLimit.SignedGrowth

/-! The actual coefficients and the density-level remainders along independently shrinking probes. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle.Matching

open Gibbs (m m_pos)
open Fluctuation (shift signedShift rateShift signedRateShift gaugeForm signedForm pf)
open Laplace.Probe (extent m_one length_le)
open Chart.Coordinates (total_small total_nonneg)
open ComplexLink (length_norm length_scale length_sq length_nonneg)
variable {N : ℕ+} {β r R δ a s t u C K B : ℝ} {c : SU2 → ℝ} {A : Tree.Links N}
variable {ι : Type*} {l : Filter ι} {n : ι → ℕ+} {b τ : ι → ℝ}
  {X : (i : ι) → Tree.Links (n i)}


theorem coefficients (hc : IsCutoff c) (hb : Tendsto b l atTop)
    (hm : Tendsto (fun i => (m (n i):ℝ)^15 / b i) l (𝓝 0))
    (ha : ∀ᶠ i in l, Forest.mass (X i) ≤ R) :
    Tendsto (fun i => shift (b i) c (Tree.lift (X i)) (X i) -
      gaugeForm c (n i) (X i) (X i) / 2) l (𝓝 0) ∧
    Tendsto (fun i => signedShift (b i) c (Tree.lift (X i)) (X i) -
      signedForm c (n i) (X i) (X i) / 2) l (𝓝 0) := by
  simpa only [wilsonAt,signedAt,if_true] using
    joint hc hb hm (tendsto_const_nhds (x:=(0:ℝ))) ha

theorem both (hc : IsCutoff c) (hb : Tendsto b l atTop)
    (hm : Tendsto (fun i => (m (n i):ℝ)^15 / b i) l (𝓝 0))
    (ht : Tendsto τ l (𝓝 0)) (hn : ∀ᶠ i in l, τ i ≠ 0)
    (ha : ∀ᶠ i in l, Forest.mass (X i) ≤ R) :
    Both c l (fun i => Tree.lift (X i) (τ i)) b (fun i => (τ i)^2) := by
  have he := shrinking hb hm
  have h1 := hb.eventually (eventually_ge_atTop 1)
  have hw : Tendsto (fun i => width (n i) (b i)) l (𝓝 0) := by
    refine squeeze_zero' (h1.mono fun i hi => (width_pos _ hi).le) ?_ he
    exact (h1.and (he.eventually (ge_mem_nhds zero_lt_one))).mono
      fun _ hi => width_small hi.1 hi.2
  obtain ⟨δ,r,_,hd,hr,_,h⟩ := full_estimate hc
  have data := ((hb.eventually h).and ((rays_local hd ht ha).and
    (hw.eventually (ge_mem_nhds hr)))).mono (fun _ hi => hi.1 _ hi.2.1 hi.2.2)
  have hu := (joint hc hb hm ht ha).1.sub (FreeHessian.varying hc ht hn ha)
  rw [sub_zero] at hu
  have hv : Tendsto (fun i => deviation (b i) c (Tree.lift (X i) (τ i)) / (τ i)^2)
      l (𝓝 0) := by
    apply hu.congr'
    filter_upwards [hn] with i hi
    rw [wilsonAt,if_neg hi,sub_sub_sub_cancel_right,rateShift,deviation,← sub_div]
  refine ⟨data.mono (fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1⟩),hv,
    hv.congr' (data.mono fun i hi => ?_)⟩
  exact congrArg (· / (τ i)^2) hi.2.2.2.2.2.1.symm

end ChargeLimit.Saddle.Matching
