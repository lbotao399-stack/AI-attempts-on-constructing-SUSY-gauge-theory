import ChargeLimit.MatchGrowth

/-! The two probes with their removable singularity filled by the true finite-coupling coefficient. -/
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


def wilsonAt (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) (t : ℝ) :=
  if t = 0 then shift β c (Tree.lift A) A else rateShift β c (Tree.lift A) t

def signedAt (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) (t : ℝ) :=
  if t = 0 then signedShift β c (Tree.lift A) A else signedRateShift β c (Tree.lift A) t

lemma angles (ht : Tendsto τ l (𝓝 0)) (ha : ∀ᶠ i in l, Forest.mass (X i) ≤ R) :
    Tendsto (fun i => |τ i| * ComplexLink.length (X i)) l (𝓝 0) := by
  have hr := ht.abs.mul_const (Real.sqrt R)
  rw [abs_zero,zero_mul] at hr
  exact squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (length_nonneg _))
    (ha.mono fun _ h => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (abs_nonneg _)) hr

lemma close {v f g : ι → ℝ} (hv : Tendsto v l (𝓝 0))
    (ha : ∀ᶠ i in l, Forest.mass (X i) ≤ R)
    (h : ∀ᶠ i in l, 0 ≤ v i ∧ |f i| ≤ v i * Forest.mass (X i) ∧
      |g i| ≤ v i * Forest.mass (X i)) :
    Tendsto f l (𝓝 0) ∧ Tendsto g l (𝓝 0) := by
  have hr := hv.mul_const R
  rw [zero_mul] at hr
  have hh (u : ι → ℝ) (hu : ∀ᶠ i in l, |u i| ≤ v i * Forest.mass (X i)) :
      Tendsto u l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hr
    filter_upwards [h,ha,hu] with i hi hx he
    rw [Real.norm_eq_abs]
    exact he.trans (mul_le_mul_of_nonneg_left hx hi.1)
  exact ⟨hh f (h.mono fun _ hi => hi.2.1),hh g (h.mono fun _ hi => hi.2.2)⟩

theorem joint (hc : IsCutoff c) (hb : Tendsto b l atTop)
    (hm : Tendsto (fun i => (m (n i):ℝ)^15 / b i) l (𝓝 0))
    (ht : Tendsto τ l (𝓝 0)) (ha : ∀ᶠ i in l, Forest.mass (X i) ≤ R) :
    Tendsto (fun i => wilsonAt (b i) c (X i) (τ i) - gaugeForm c (n i) (X i) (X i) / 2) l (𝓝 0) ∧
    Tendsto (fun i => signedAt (b i) c (X i) (τ i) - signedForm c (n i) (X i) (X i) / 2) l (𝓝 0) := by
  obtain ⟨δ,P,hd,hP,h⟩ := quantitative hc
  have hu := shrinking hb hm
  have he := angles ht ha
  have hv := (hu.add he).const_mul P
  rw [zero_add,mul_zero] at hv
  refine close hv ha ?_
  filter_upwards [hb.eventually h,hu.eventually (gt_mem_nhds hd),he.eventually (gt_mem_nhds hd),
    hb.eventually (eventually_ge_atTop 1)] with i hi hx hy h1
  obtain ⟨hw,hs,hr⟩ := hi hx (X i)
  refine ⟨mul_nonneg hP.le (add_nonneg (balance_pos _ h1).le
    (mul_nonneg (abs_nonneg _) (length_nonneg _))),?_⟩
  by_cases h0 : τ i = 0
  · simpa only [wilsonAt,signedAt,if_true,h0,abs_zero,zero_mul,add_zero] using And.intro hw hs
  simpa only [wilsonAt,signedAt,if_neg h0] using (hr (τ i) h0 hy).2.2

end ChargeLimit.Saddle.Matching
