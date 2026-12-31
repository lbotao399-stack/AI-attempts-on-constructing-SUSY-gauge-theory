import ChargeLimit.CubeIntegral

/-! Contact estimates can be tested along any joint cutoff and volume
filter. There is no restriction on how the two limits are related. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}


variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u : ι → ℝ}

structure Scaling (l : Filter ι) (n : ι → ℕ+) (u : ι → ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < u i
  spacing : Tendsto u l (𝓝 0)
  period : Tendsto (fun i => (n i : ℝ) * u i) l atTop

lemma Scaling.vanish (h : Scaling l n u) (d : ℕ) {j : ℕ} (hj : 0 < j) :
    Tendsto (fun i => meshError (n i) (u i) d j) l (𝓝 0) := by
  have hr : Tendsto (fun i => 2 / ((n i:ℝ)*u i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.period
  simpa only [meshError,mul_zero,zero_pow hj.ne',add_zero] using
    (((h.spacing.const_mul (2:ℝ)).const_mul ((3:ℝ)^d)).add (hr.pow j))

theorem Scaling.uniform (h : Scaling l n u) {j : ℕ} (hj : 0 < j)
    {f : ι → 𝓢(Points k,ℂ)} {K : ℝ}
    (hb : ∀ᶠ i in l, bound k (degree k) j (f i) ≤ K) :
    Tendsto (fun i => quadrature (n i) (u i) (f i) - ∫ x, f i x) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := ((h.vanish (degree k) hj).mul_const K).mul_const (mass k)
  rw [zero_mul,zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h.pos,h.spacing.eventually (gt_mem_nhds zero_lt_one),hb] with i hi hu hK
  exact (estimate (n i) j (f i) hi hu.le).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hK (by unfold meshError; positivity)) (mass_nonneg k))

theorem Scaling.converges (h : Scaling l n u) (f : 𝓢(Points k,ℂ)) :
    Tendsto (fun i => quadrature (n i) (u i) f) l (𝓝 (∫ x, f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero,← tendsto_zero_iff_norm_tendsto_zero]
  exact h.uniform (f:=fun _ => f) (j:=1) (by decide) (Eventually.of_forall fun _ => le_rfl)

end ChargeLimit.Cubes
