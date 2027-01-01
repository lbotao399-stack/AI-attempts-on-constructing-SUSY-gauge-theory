import ChargeLimit.Plaquettes.Amplitude

/-! An integral-free criterion also works after multiplication by an arbitrary positive weight. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Contact (weight distributionAt Protected)
open Bulk (count)
open scoped SchwartzMap
variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {a β : ι → ℝ} {z : ι → ℂ}
  {R : ℝ} {c : SU2 → ℝ} {i j : Fin 4} {L : Ordered.Regulators}

structure Path (l : Filter ι) (n : ι → ℕ+) (a β : ι → ℝ) (c : SU2 → ℝ) (R : ℝ) : Prop
    extends Protected l n a c where
  coupling : Tendsto β l atTop
  nonneg : 0 ≤ R
  growth : ∀ᶠ r in l, Real.log (β r) ≤ R * count (n r)

theorem Path.rate (p : Path l n a β c R) (z : ι → ℂ) (h : i ≠ j) {v : ι → ℝ}
    (hv : ∀ᶠ r in l, 0 ≤ v r) :
    Tendsto (fun r => ‖weight n a β c z i j r‖ * v r) l (𝓝 0) ↔
      Tendsto (fun r => sizeScale a β z r * v r) l (𝓝 0) := by
  obtain ⟨H⟩ := fluctuations p.cutoff p.nonneg
  have hb := H.amplitude p.cutoff p.toScaling p.coupling p.growth z h
  constructor
  · intro ht
    have he := ht.div_const H.low
    rw [zero_div] at he
    refine squeeze_zero' ?_ ?_ he
    · filter_upwards [hb,hv] with r hr hu
      exact mul_nonneg hr.1 hu
    filter_upwards [hb,hv] with r hr hu
    rw [le_div_iff₀ H.low_pos,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hr.2.1 hu
  intro ht
  have he := ht.mul_const H.hi
  rw [zero_mul] at he
  refine squeeze_zero' ?_ ?_ he
  · exact hv.mono fun r hr => mul_nonneg (norm_nonneg _) hr
  filter_upwards [hb,hv] with r hr hu
  rw [mul_right_comm _ _ H.hi]
  exact mul_le_mul_of_nonneg_right hr.2.2 hu

theorem Path.vanish [l.NeBot] (p : Path l n a β c R) (z : ι → ℂ) (h : i ≠ j) :
    Tendsto (distributionAt n a β c z i j) l (𝓝 0) ↔
      Tendsto (sizeScale a β z) l (𝓝 0) := by
  have he := p.rate z h (v:=fun _ => 1) (Eventually.of_forall fun _ => zero_le_one)
  simp only [mul_one,← tendsto_zero_iff_norm_tendsto_zero] at he
  rw [← he]
  constructor
  · intro ht
    obtain ⟨w,hw,hd⟩ := (p.classify _).mp ht
    have hw' := (smul_eq_zero.mp hd.symm).resolve_right Contact.delta_ne
    rwa [hw'] at hw
  intro ht
  exact (p.classify _).mpr ⟨0,ht,(zero_smul ℂ Contact.delta).symm⟩

end ChargeLimit.Plaquettes
