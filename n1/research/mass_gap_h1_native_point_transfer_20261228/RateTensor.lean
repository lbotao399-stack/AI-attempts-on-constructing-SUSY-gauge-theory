import D4Bridge.RateDecay
import D4Bridge.RateGrowth

/-! A single dyadic sequence is enough at every nonnegative
real exponent. The family threshold follows by finite intersection. -/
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

def RateRings : Prop :=
  CofinalRings S dyadicEnergy (rateArray S dyadicEnergy (X.fields.form a) d) atTop

theorem rate_dyadic (hd : 0 ≤ d) (w : WardLocality X.fields) (hv : RateVacuum X a d)
    (hr : RateRings X a d) :
    Tendsto (fun i => ‖originOp (X.fields.form a) (dyadicEnergy i)‖ / dyadicEnergy i ^ d)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := hr
  obtain ⟨B,n,hB⟩ := rate_envelope S (X.fields.form a) d hd (by
    simpa only [pow_zero] using (h 0).2)
  obtain ⟨p,hp⟩ := exists_nat_gt d
  have hD := rate_raw S dyadicEnergy (X.fields.form a) d dyadic_pos dyadic_le_one hp.le hB
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hU
  refine rate_decay X a dyadicEnergy d U hU dyadic_pos dyadic_le_one
    (dyadic_zero id strictMono_id) w hp.le hB hv ?_
  intro f _
  obtain ⟨A,hA,hb⟩ := cofinal_sample S dyadicEnergy _ dyadic_pos hD
    (F:=atTop) ⟨C,hC,h⟩ f
  exact ⟨A,hA,fun k hk => (hb k hk).filter_mono hU⟩

theorem rate_limit (hd : 0 ≤ d) (w : WardLocality X.fields) (hv : RateVacuum X a d)
    (hr : RateRings X a d) :
    Tendsto (fun E : ℝ => ‖originOp (X.fields.form a) E‖ / E^d)
      (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun δ hδ => ?_)
  have h := rate_dyadic X a d hd w hv hr
  filter_upwards [self_mem_nhdsWithin,
    rate_small S (X.fields.form a) d hd h (δ/2) (half_pos hδ)] with E hE hc
  have h₀ : 0 < E := hE
  have hp := Real.rpow_pos_of_pos h₀ d
  rw [dist_zero_right,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hp.le)]
  exact ((div_le_iff₀ hp).mpr hc).trans_lt (half_lt_self hδ)

variable {κ : Type*} [Fintype κ] [Nonempty κ]

theorem rate_tensor (b : κ → ι) (hd : 0 ≤ d) (w : WardLocality X.fields)
    (hv : ∀ j, RateVacuum X (b j) d) (hr : ∀ j, RateRings X (b j) d) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), magnitude (fun j => originOp (X.fields.form (b j))) E ≤ δ * E^d := by
  filter_upwards [eventually_all.mpr (fun j => rate_small S (X.fields.form (b j)) d hd
    (rate_dyadic X (b j) d hd w (hv j) (hr j)) δ hδ)] with E hE
  exact Finset.sup'_le _ _ (fun j _ => hE j)

#print axioms XuGap.NativeSchwartz.RateRings
#print axioms XuGap.NativeSchwartz.rate_dyadic
#print axioms XuGap.NativeSchwartz.rate_limit
#print axioms XuGap.NativeSchwartz.rate_tensor
end XuGap.NativeSchwartz
